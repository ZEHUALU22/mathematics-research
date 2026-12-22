"""Recheck the reachable constants of a local theorem in an empty environment.

Use after build.py. The two checkers use the pinned upstream wrappers with
their original integrity checks. Both share the Lean module loader and
the traversal that defines the proof closure.
"""
from pathlib import Path
from datetime import datetime, timezone
from collections import Counter
import argparse, hashlib, json, os, subprocess, time
from build import paths, modules, file_of
from checker import require, digest, exe


def identity(root,lean,math,env,module):
    src=root/"src"
    release=json.loads((root/"sources.json").read_bytes())
    deps=modules(src,module)
    hashes={}
    def get(m):
        if m in hashes:
            return hashes[m]
        rel=file_of(m)
        raw=(src/rel).read_bytes()
        require(digest(raw)==release[rel],"changed source "+rel)
        h=hashlib.sha256(raw)
        for i in sorted(deps[m]):
            h.update(i.encode())
            h.update(get(i).encode())
        obj=(root/"obj"/rel).with_suffix(".olean")
        require(obj.is_file() and obj.stat().st_size,"missing object "+m)
        require(obj.with_suffix(".tag").read_text()==h.hexdigest(),"outdated build "+m)
        hashes[m]=h.hexdigest()
        return hashes[m]
    root_digest=get(module)
    require(len(hashes)==len(deps),"incomplete import traversal")
    version=subprocess.check_output([str(lean/"bin"/"lean"),"--version"],cwd=src,env=env,text=True).strip()
    require("version 4.34.1," in version,"wrong toolchain")
    pins={}
    for pack in json.loads((root/"upstream/uniform/lake-manifest.json").read_bytes())["packages"]:
        name=pack["name"]
        path=math if name=="mathlib" else math/".lake/packages"/name
        rev=subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
        require(rev==pack["rev"],"wrong pin "+name)
        pins[name]=rev
    return dict(lean=version,module=module,input_digest=root_digest,modules=len(hashes),
                by_namespace=dict(Counter(m.split(".")[0] for m in hashes)),pins=pins,
                manifest_sha256=digest((root/"sources.json").read_bytes()))


def replay(root,lean,math,module,theorem,method):
    env=paths(root,lean,math)
    env["LEAN_NUM_THREADS"]="1"
    record=identity(root,lean,math,env,module)
    record["theorem"]=theorem
    record["method"]=method
    up=root/"upstream"/"uniform"
    if method=="kernel":
        cmd=[str(lean/"bin"/"lean"),"-j1","--run",str(up/"Verify.lean"),module,theorem]
        goal="OK: fresh kernel replay of "+theorem
        record["verification_source_sha256"]=digest((up/"Verify.lean").read_bytes())
    elif method=="lean4lean":
        wd=root/"independent"
        cmd=[str(exe(wd)),module,theorem]
        chk=json.loads((wd/"checker.json").read_bytes())
        require(digest(exe(wd).read_bytes())==chk["exe_sha256"],"checker digest mismatch")
        record["checker"]=chk["exe_sha256"]
        record["verification_source_sha256"]=digest((up/"verification/VerifyIndependent.lean").read_bytes())
        goal="OK: fresh Lean4Lean replay of "+theorem
    else:
        raise ValueError(method)
    prefix=root/"logs"/(theorem+"."+method)
    record["started_utc"]=datetime.now(timezone.utc).isoformat()
    start=time.monotonic()
    print(method,theorem,record["modules"],"source modules",flush=True)
    with Path(str(prefix)+".log").open("wb") as log:
        proc=subprocess.run(cmd,cwd=root/"src",env=env,stdout=log,stderr=subprocess.STDOUT)
    text=Path(str(prefix)+".log").read_text(encoding="utf8",errors="replace")
    record.update(returncode=proc.returncode,seconds=round(time.monotonic()-start,2),
                  finished_utc=datetime.now(timezone.utc).isoformat(),transcript=text)
    record["ok"]=proc.returncode==0 and goal in text and "sorryAx" not in text
    Path(str(prefix)+".json").write_text(json.dumps(record,indent=2),encoding="utf8")
    print(text[-600:].strip(),"finished after",record["seconds"],"seconds",flush=True)
    require(record["ok"],("replay failed",method,theorem,proc.returncode))


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    for key in ("root","lean","math"):
        ap.add_argument(key,type=Path)
    ap.add_argument("--module",default="BlockATG.Erdos686")
    ap.add_argument("--theorem",default="BlockATG.not_erdos_686")
    ap.add_argument("--method",choices=["kernel","lean4lean","both"],default="kernel")
    a=ap.parse_args()
    for method in (["kernel","lean4lean"] if a.method=="both" else [a.method]):
        replay(a.root.resolve(),a.lean.resolve(),a.math.resolve(),a.module,a.theorem,method)
