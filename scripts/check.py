"""Fast integrity, recorded evidence and finite checks. Does not invoke Lean."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from link import ROOT, COMMIT, MATHLIB, TOOL, plan


def need(ok, what):
    if not ok:
        raise SystemExit(f"FAIL {what}")


def read(p):
    return (ROOT/p).read_text(encoding="utf8")


def main():
    need(sys.version_info >= (3, 10), "Python 3.10+ required")
    seen = set()
    for line in read("SHA256SUMS").splitlines():
        digest, path = line.split("  ", 1)
        p = ROOT/path
        need(path not in seen and p.resolve().is_relative_to(ROOT) and not p.is_symlink(), path)
        need(hashlib.sha256(p.read_bytes()).hexdigest() == digest, path)
        seen.add(path)
    print(f"Verified {len(seen)} SHA-256 entries", flush=True)
    need(read("lean-toolchain").strip() == TOOL, "toolchain")
    need(hashlib.sha256((ROOT/"verification/Target.lean").read_bytes()).hexdigest() ==
         "67e5450ff6f481f255724c263eee9d61fa1ee5598dad209157e3fbff400564cc", "target")
    sources, layers = plan()
    need((len(sources), len(layers)) == (68, 18), "import graph")
    for p in ["Ramsey", "verification", "external", "scripts", "tests", "replay"]:
        for child in (ROOT/p).glob("*"):
            if child.suffix in {".lean", ".py", ".js", ".sh"}:
                need(child.relative_to(ROOT).as_posix() in seen, f"unlisted file {child}")
    log = read("evidence/link-serial.txt")
    need(COMMIT in log and MATHLIB in log and "PASS: compiled the actual Gupta bridge" in log,
         "pinned linked build log")
    mods = re.findall(r"^compiled (\S+)$", log, re.M)
    need(len(mods) == len(sources) and set(mods) == set(sources), "build list")
    for path, wanted in [("replay-modules", set(sources) - {"Ramsey"}),
                         ("replay-extra", {"ExactAudit", "LinkedAudit",
                                           "EffectiveBGT.QuasipolyBGT", "EffectiveBGT.ProgressionSubgroup"})]:
        exits = re.findall(r"^EXIT (\S+) (.*)$", read("evidence/"+path+".txt"), re.M)
        need(len(exits) == len(wanted) and {m for m,s in exits if s == "0"} == wanted, path)
    exact = read("evidence/exact-audit.txt")
    need("Exact syntactic theorem type: SymmetricRamseyTarget (no binders)." in exact, "type")
    need("Ramsey.alon_symmetric: [propext, Classical.choice, Quot.sound]" in exact, "axioms")
    need("Lean default kernel accepts the solution" in read("evidence/export-replay.txt"), "replay log")
    need("PASS target body definitional equality" in read("evidence/replay-compare.txt"), "target comparison")
    need("declaration type mismatch" in read("evidence/negative.txt"), "negative control")
    print("Recorded evidence and 68-module plan consistent", flush=True)
    js = subprocess.check_output(["node", "tests/decoder.js"], cwd=ROOT, text=True)
    need(json.loads(js) == json.loads(read("verification/decoder.txt")), "decoder regression")
    cases = subprocess.check_output([sys.executable, "tests/orbits.py"], cwd=ROOT, text=True)
    need(cases == read("evidence/orbits.txt"), "orbit regression")
    print(cases, end="")
    print("PASS finite tests and release checks. No Lean compilation performed.")


if __name__ == "__main__":
    main()
