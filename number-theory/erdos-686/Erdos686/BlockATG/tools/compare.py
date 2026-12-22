"""Elaborate the target statements separately, then compare compiled expressions.
Usage: compare.py ROOT LEAN MATHLIB [--prepare-only] [--fc path/to/686.lean]
The optional file must be the Formal Conjectures source named in Targets.lean.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse, json, os, subprocess
from checker import digest, require
from build import paths
from replay import identity

HERE=Path(__file__).resolve().parent
FC_URL=("https://github.com/google-deepmind/formal-conjectures/blob/"
        "d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/686.lean")


def check_fc(fc,targets):
    src=fc.read_text(encoding="utf8")
    report={"source":FC_URL,"sha256_lf":digest(src.encode())}
    for thm,goal in (("erdos_686","Main686"),("erdos_686.variants.square","Square686")):
        rhs=src.split("theorem "+thm+" :\n")[1].split(" := by")[0].strip()
        require("def "+goal+" : Prop :=\n  ¬ ("+rhs+")" in targets,goal)
        report[thm]={"negation":goal,"source_body":rhs}
    return report


def main():
    ap=argparse.ArgumentParser()
    for key in ("root","lean","math"):
        ap.add_argument(key,type=Path)
    ap.add_argument("--prepare-only",action="store_true")
    ap.add_argument("--fc",type=Path)
    a=ap.parse_args()
    root,lean,math=map(Path.resolve,(a.root,a.lean,a.math))
    wd=root/"comparison"
    wd.mkdir(exist_ok=True)
    env=paths(root,lean,math)
    report=identity(root,lean,math,env,"BlockATG.All")
    report["start_utc"]=datetime.now(timezone.utc).isoformat()
    for file in ("Compare.lean","Targets.lean"):
        data=(HERE/file).read_bytes()
        (wd/file).write_bytes(data)
        report[file]=digest(data)
    if a.fc:
        report["source_questions"]=check_fc(a.fc,(wd/"Targets.lean").read_text(encoding="utf8"))
        print("Both negations checked against the original statements",flush=True)
    def run(tag,opts,dirs):
        cfg=dict(env,LEAN_PATH=dirs,LEAN_NUM_THREADS="1")
        p=subprocess.run([str(lean/"bin"/"lean"),"-j1",*opts],env=cfg,cwd=wd,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (root/"logs"/(tag+".log")).write_bytes(p.stdout)
        s=p.stdout.decode("utf8",errors="replace")
        print(s.strip(),flush=True)
        require(p.returncode==0,tag)
        return s
    ext=env["LEAN_PATH"].split(os.pathsep)[1:]
    run("Targets",["-o","Targets.olean","Targets.lean"],os.pathsep.join(ext))
    if a.prepare_only:
        return
    log=run("Compare",["--run","Compare.lean"],str(wd)+os.pathsep+env["LEAN_PATH"])
    require(log.count("type matches separately elaborated")==5 and
            log.count("OK: compared types")==5,"incomplete comparison")
    report.update(ok=True,transcript=log,finish_utc=datetime.now(timezone.utc).isoformat())
    (root/"logs/Compare.json").write_bytes(json.dumps(report,indent=2,ensure_ascii=False).encode())


if __name__=="__main__":
    main()
