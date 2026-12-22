"""Check the consistency of replay records against the local mathematical sources.
This does not run Lean. With no arguments it verifies the packaged evidence.
--collect RUNDIR is reserved for collecting transcripts after both targets ran.
"""
import argparse, json, re
from pathlib import Path
from inventory import inventory
from checker import require, digest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EVIDENCE = ROOT / "evidence"
MATCH = [("not_erdos_686", "Main686"), ("not_erdos_686_square", "Square686"),
         ("forbidden_progression", "Progression686"), ("many_prime_factors", "ManyFactors"),
         ("common_divisor", "DivisorBound")]
TARGETS = [("not_erdos_686", "Erdos686"), ("verified_results", "All")]


def check(run=None):
    inv = inventory(ROOT)
    rows = {}
    if run is not None:
        require(inventory(run) == inv, "regenerated source mismatch")
    def read(name):
        base = EVIDENCE if run is None else run/("independent" if name == "checker.json" else "logs")
        rows[name] = (base/name).read_bytes()
        return rows[name]
    def data(name):
        return json.loads(read(name + ".json"))
    def log(name):
        return read(name + ".log").decode("utf8")
    def emit(name, value):
        if run is None:
            require(data(name) == value, "record does not match " + name)
        else:
            rows[name+".json"] = (json.dumps(value, indent=2, sort_keys=True)+"\n").encode()
    def ident(rec, mod):
        t = inv["targets"][mod]
        require(rec["module"] == mod and rec["input_digest"] == t["input_digest"] and
                rec["modules"] == t["files"] and rec["by_namespace"] == t["names"] and
                rec["manifest_sha256"] == inv["manifest_sha256"], mod)
    emit("inventory", inv)
    up = ROOT/"upstream/uniform"
    pins = {r["name"]:r["rev"] for r in json.loads((up/"lake-manifest.json").read_bytes())["packages"]}
    checker = data("checker")
    blobs = {p:h for h,p in [l.split("  ",1) for l in
             (up/"verification/checker-blobs.txt").read_text(encoding="utf8").splitlines()]}
    wrappers = {m:digest((up/f).read_bytes()) for m,f in [
        ("kernel","Verify.lean"), ("lean4lean","verification/VerifyIndependent.lean")]}
    require(len(blobs) == 27 and blobs == checker["source_blobs"] and
            checker["entry_sha256"] == wrappers["lean4lean"], "checker record")
    cmp = data("Compare")
    ident(cmp, "BlockATG.All")
    require(cmp["ok"] and cmp["transcript"] == log("Compare") and
            cmp["pins"] == pins and cmp["lean"] == checker["lean"], "comparison record")
    for f in ("Compare.lean", "Targets.lean"):
        require(digest((HERE/f).read_bytes()) == cmp[f], f)
    for thm, goal in MATCH:
        require("OK: BlockATG."+thm+" type matches separately elaborated "+goal+"." in
                cmp["transcript"], thm)
    q = cmp["source_questions"]
    require(q["sha256_lf"] == "edca997d47e3773a0b623d923582e2fb10ca61ecb42b7d330c7ae1650d72d9f6",
            "original question source")
    for key, goal in [("erdos_686","Main686"), ("erdos_686.variants.square","Square686")]:
        require("def "+goal+" : Prop :=\n  ¬ ("+q[key]["source_body"]+")" in
                (HERE/"Targets.lean").read_text(encoding="utf8"), goal)
    summary = dict(lean=cmp["lean"], pins=pins, total=inv["total"],
                   manifest_sha256=inv["manifest_sha256"], targets_compared=len(MATCH),
                   replay={}, build={})
    for name, entry in TARGETS:
        thm, mod = "BlockATG."+name, "BlockATG."+entry
        target = inv["targets"][mod]
        b = data(mod)
        require(b["module"] == mod and b["checked"] == target["files"] and
                b["target_input_digest"] == target["input_digest"] and
                not any(b[k] for k in ("failed","pending","skipped")), mod)
        require("'"+thm+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in
                log(mod), mod)
        summary["build"][mod] = dict(compiled=b["built"], total=b["checked"],
                                     reused=b["checked"]-b["built"])
        results = summary["replay"][thm] = {}
        for method in ("kernel","lean4lean"):
            tag = thm+"."+method
            rec = data(tag)
            ident(rec, mod)
            t = log(tag)
            require(rec["ok"] and rec["returncode"]==0 and rec["theorem"]==thm and
                    rec["method"] == method and rec["transcript"] == t and
                    rec["verification_source_sha256"] == wrappers[method] and
                    rec["lean"] == cmp["lean"] and rec["pins"] == pins and
                    "sorryAx" not in t and ("OK: fresh "+method+" replay of "+thm).lower() in t.lower(),tag)
            m = re.search(r'Reachable constants: (\d+); axioms: \[([^\]]+)\]',t)
            require(m and set(m[2].split(', ')) == {'propext','Classical.choice','Quot.sound'},tag)
            stats = dict(constants=int(m[1]), seconds=rec["seconds"], ok=True,
                         started=rec["started_utc"], finished=rec["finished_utc"])
            if method == "lean4lean":
                require(rec["checker"]==checker["exe_sha256"], tag)
                stats["declarations"] = int(re.search(r'Lean4Lean replayed (\d+) declarations',t)[1])
            results[method] = stats
        require(results["kernel"]["constants"]==results["lean4lean"]["constants"],thm)
    emit("summary", summary)
    if run is not None:
        EVIDENCE.mkdir(exist_ok=True)
        for p, raw in rows.items():
            (EVIDENCE/p).write_bytes(raw)
    print("Consistent records for",len(MATCH),"targets and",2*len(TARGETS),"replays")
    print("This command checked records only. Use replay.py to check the proofs.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--collect", type=Path)
    check(ap.parse_args().collect)
