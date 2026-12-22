"""Verify source bytes and the two import closures without a Lean installation."""
from pathlib import Path, PurePosixPath
import hashlib,json,sys
from collections import Counter
from build import modules,file_of
from checker import require,digest


def unique(pairs):
    obj=dict(pairs)
    require(len(obj)==len(pairs),"duplicate key")
    return obj

def regular(root,name):
    rel=PurePosixPath(name)
    require(not rel.is_absolute() and rel.as_posix()==name and
            ".." not in rel.parts and ":" not in name and "\\" not in name,name)
    p=root/rel
    require(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(root.resolve()),name)
    return p

def inventory(root):
    root=Path(root)
    src=root/'src'
    raw=(root/'sources.json').read_bytes()
    manifest=json.loads(raw,object_pairs_hook=unique)
    require(len(manifest)==754,"wrong source count")
    require({p.relative_to(src).as_posix() for p in src.rglob("*.lean")}==set(manifest),
            "source tree does not match manifest")
    for k,sha in manifest.items():
        f=regular(src,k)
        require(digest(f.read_bytes())==sha,k)
    goals={'BlockATG.Erdos686':751,'BlockATG.All':754,
           'BlockATG.Application':692,'BlockATG.PrimeDistance':54,'BlockATG.Forbidden':8}
    summary=dict(manifest_sha256=digest(raw),total=len(manifest),targets={})
    union=set()
    for mod,count in goals.items():
        deps=modules(src,mod)
        require(len(deps)==count,mod)
        union.update(file_of(m) for m in deps)
        hashes={}
        def walk(m):
            if m in hashes: return hashes[m]
            h=hashlib.sha256((src/file_of(m)).read_bytes())
            for i in sorted(deps[m]):
                h.update(i.encode())
                h.update(walk(i).encode())
            hashes[m]=h.hexdigest()
            return hashes[m]
        summary["targets"][mod]=dict(files=len(deps),input_digest=walk(mod),
            names=dict(sorted(Counter(m.split(".")[0] for m in deps).items())))
    require(union==set(manifest),"source union mismatch")
    return summary


def verify_bundle(root):
    root=Path(root)
    checksum=root/'SHA256SUMS'
    if checksum.exists():
        entries={}
        for line in checksum.read_text(encoding="utf8").splitlines():
            sha,file=line.split("  ",1)
            require(file not in entries,file)
            require(digest(regular(root,file).read_bytes())==sha,file)
            entries[file]=sha
        for folder in ("src","tools","upstream","evidence"):
            for p in (root/folder).rglob("*"):
                if p.is_file() and "__pycache__" not in p.parts:
                    require(p.relative_to(root).as_posix() in entries,"unlisted file "+p.name)
        require({"sources.json","README.md","lean-toolchain"}<=set(entries),"missing metadata")
        print("Package fingerprints checked",len(entries))
    report=inventory(root)
    print("Mathematical source files",report["total"],report["manifest_sha256"])
    for k,row in report["targets"].items():
        print(k,row["files"],row["input_digest"])
    if (root/'evidence/inventory.json').exists():
        require(report==json.loads((root/'evidence/inventory.json').read_bytes()),"different input chain")
    print("Source verification only. This did not recheck proofs.")


if __name__=='__main__':
    verify_bundle(Path(sys.argv[1]) if len(sys.argv)>1 else Path.cwd())
