"""Build the optional independent checker from 27 pinned source files.
Adapted for offline Windows and Unix use from the Apache-2.0 script
uniform/verification/replay.py in famininoo/singmaster-lean d645e6b0.
The checker never imports a proof module at compile time.
"""
from build import paths, file_of
from pathlib import Path
from graphlib import TopologicalSorter
import hashlib, json, os, re, sys, subprocess, zipfile, time

REF = "0985461090fdbfc0d69aaf3454bbf9fc25679431"
URL = "https://codeload.github.com/digama0/lean4lean/zip/"+REF


def require(cond, message):
    if not cond:
        raise RuntimeError(str(message))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def exe(wd):
    return wd/("VerifyIndependent.exe" if os.name == "nt" else "VerifyIndependent")


def main():
    root, lean, math, arch = map(lambda s: Path(s).resolve(),sys.argv[1:5])
    wd = root/"independent"
    wd.mkdir(exist_ok=True)
    meta = root/"upstream"/"uniform"/"verification"
    batt = math/".lake"/"packages"/"batteries"
    hashes = {path:h for h,path in [s.split("  ",1) for s in
              (meta/"checker-blobs.txt").read_text(encoding="utf8").splitlines()]}
    require(len(hashes)==27,"wrong source inventory")
    text,dep = {},{}
    with zipfile.ZipFile(arch) as z:
        for name, h in hashes.items():
            require(re.fullmatch(r"(Batteries|Lean4Lean)(/\w+)+\.lean",name),name)
            data = (batt/name).read_bytes() if name.startswith('Batteries/') else z.read("lean4lean-"+REF+"/"+name)
            blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
            if blob != h and b"\r\n" in data:
                data = data.replace(b"\r\n",b"\n")
                blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
            require(blob==h,("Git blob mismatch",name))
            text[name[:-5].replace("/",".")]=data
    text["VerifyIndependent"]=(meta/"VerifyIndependent.lean").read_bytes()
    for m,data in text.items():
        imports=re.findall(r"^(?:(?:meta|public|private) )*import (?:all )?([\w.]+)",data.decode(),re.M)
        dep[m]=[x for x in imports if x.split('.')[0] not in ("Std","Lean","Init")]
        require(all(i in text for i in dep[m]),(m,dep[m]))
        f=wd/file_of(m)
        f.parent.mkdir(exist_ok=True,parents=True)
        if not f.exists() or f.read_bytes()!=data:
            f.write_bytes(data)
    env = paths(root,lean,math)
    env["LEAN_PATH"]=str(wd)
    env["LEAN_NUM_THREADS"]="1"
    version=subprocess.check_output([str(lean/"bin"/"lean"),"--version"],cwd=wd,env=env,text=True).strip()
    require("version 4.34.1," in version,version)
    order=list(TopologicalSorter(dep).static_order())
    print(version,"checked 27 source blobs",flush=True)
    def command(cmd):
        cmd[0] = str(lean/"bin"/cmd[0])
        subprocess.run(cmd,check=True,cwd=wd,env=env)
    tags={}
    objects=[]
    start=time.monotonic()
    for i,m in enumerate(order):
        p=m.replace(".","/")
        f=Path("out")/p
        tag=wd/f.with_suffix(".tag")
        tag.parent.mkdir(exist_ok=True,parents=True)
        sha=digest(text[m]+version.encode()+''.join(tags[d] for d in dep[m]).encode())
        tags[m]=sha
        obj=f.with_suffix(".o").as_posix()
        objects.append(obj)
        if tag.is_file() and tag.read_text()==sha and (wd/obj).is_file() and (wd/(p+'.olean')).is_file():
            continue
        print(i+1,"/",len(order),m,flush=True)
        c=f.with_suffix(".c").as_posix()
        command(["lean","-j1","-o",p+".olean","-c",c,p+".lean"])
        command(["leanc","-O2","-c",c,"-o",obj])
        tag.write_text(sha,encoding="ascii")
    command(["leanc","-o",exe(wd).name,*objects])
    require(exe(wd).is_file(),exe(wd))
    report=dict(lean=version,source=URL,archive_sha256=digest(arch.read_bytes()),
                source_blobs=hashes,entry_sha256=digest(text["VerifyIndependent"]),
                exe_sha256=digest(exe(wd).read_bytes()),seconds=round(time.monotonic()-start,2))
    (wd/"checker.json").write_bytes(json.dumps(report,indent=2).encode())
    print("OK independent checker",report["exe_sha256"],flush=True)


if __name__=="__main__":
    main()
