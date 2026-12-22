"""Generate a separate two-block proof project from the published Apache-2.0 source.
Run port.py ZIP PROJECT. Files in PROJECT/src and PROJECT/upstream are generated.
The input ZIP is never modified. The original main theorems are not build targets.
"""
from pathlib import Path
from hashlib import sha256
import json, re, sys, zipfile
from build import modules

BASE=Path(__file__).parent
REV="d645e6b0d695ce6121d4e5594a84c00d60c6ecdd"
PREFIX="singmaster-lean-"+REV+"/"
NOTICE="""/- Modified for a separate common-divisor theorem on pairs of falling factorials,
2026-12-22. Derived from famininoo/singmaster-lean, uniform, commit
d645e6b0d695ce6121d4e5594a84c00d60c6ecdd. See upstream/LICENSE and NOTICE.
This file belongs to the BlockATG project. -/
"""

def publish(p,data):
    p.parent.mkdir(exist_ok=True,parents=True)
    if not p.exists() or p.read_bytes()!=data:
        p.write_bytes(data)

def main():
    root=Path(sys.argv[2]).resolve()
    src=root/"src"
    with zipfile.ZipFile(sys.argv[1]) as z:
        if len(z.namelist()) != len(set(z.namelist())):
            raise ValueError("duplicate archive paths")
        def get(name):
            return z.read(PREFIX+name)
        manifest=get("SHA256SUMS")
        if sha256(manifest).hexdigest()!="7f7c5c4b72da73084e5c8b49da661b87c17140638729bccf1d4b3ed3bd542576":
            raise ValueError("check upstream pin")
        files={p:h for h,p in [x.split("  ",1) for x in manifest.decode().splitlines()]}
        def checked(f):
            data=get(f)
            if files[f]!=sha256(data).hexdigest():
                raise ValueError(f)
            return data
        for f in ("LICENSE","NOTICE","LICENSING.md","uniform/OAI-LICENSE.txt","uniform/PORTS.md",
                  "uniform/OAI-commit.txt","uniform/upstream-blobs.txt",
                  "uniform/lean-toolchain","uniform/lake-manifest.json"):
            publish(root/"upstream"/f,checked(f))
        seen=set()
        def visit(mod):
            if mod in seen or not mod.startswith(("BlockATG.","OAI.")):
                return
            seen.add(mod)
            rel=mod.replace(".","/")+".lean"
            name="uniform/"+rel.replace("BlockATG/","Singmaster/")
            raw=checked(name)
            if mod.startswith("BlockATG."):
                orig=raw.decode()
                from transform import transform
                s=transform(rel[9:-5],orig)
                raw=(NOTICE+s.replace("Singmaster","BlockATG")).encode()
            publish(src/rel,raw)
            for i in re.findall(r'^(?:(?:public|private|meta|all)\s+)*import (?:all )?(\S+)',raw.decode(),re.M):
                visit(i)
        visit("BlockATG.Outer")
        from mass import adapt
        publish(src/"BlockATG/FactorMass.lean",(NOTICE+adapt(checked)).encode())
        seen.add("BlockATG.FactorMass")
        from inner import generate
        generate(get,files,root,seen,publish)
        for f in ("Estimate","Uniform","Application","ExactTarget",
                  "PrimeDistance","Ratio","Centered",
                  "LargeLength","Forbidden","Erdos686","Sparse","Many","All"):
            publish(src/("BlockATG/"+f+".lean"),(BASE.parent/"src"/"BlockATG"/(f+".lean")).read_bytes())
            seen.add("BlockATG."+f)
        needed=set(modules(src,"BlockATG.All"))
        if len(needed) != 754 or seen != needed:
            raise ValueError(("unexpected source set", seen ^ needed))
        print("generated dependency closure",len(seen))
        files_out={}
        for m in sorted(seen):
            name=m.replace(".","/")+".lean"
            files_out[name]=sha256((src/name).read_bytes()).hexdigest()
        publish(root/"sources.json",json.dumps(files_out,indent=2).encode())

if __name__=="__main__":
    main()
