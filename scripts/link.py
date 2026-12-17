"""Build the actual linked theorem inside the pinned upstream 'lake env'.
Run --plan anywhere to check only the import graph. Requires Python 3.10+.
"""
from __future__ import annotations
import argparse
import concurrent.futures as cf
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from contextlib import nullcontext

ROOT = Path(__file__).resolve().parents[1]
COMMIT = "2e68fdef246ac4b50fc6c8b9e72a158409d532f5"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TOOL = "leanprover/lean4:v4.36.0"


def check_env():
    def read(*cmd):
        return subprocess.check_output(cmd, encoding="utf-8").strip()
    if not (Path("lean-toolchain").exists() and Path("lean-toolchain").read_text().strip() == TOOL):
        raise SystemExit("Run inside the pinned effective-approximate-groups/lean via lake env")
    if read("git", "rev-parse", "HEAD") != COMMIT:
        raise SystemExit("Different upstream commit")
    if read("git", "status", "--porcelain", "--untracked-files=no", "--", "."):
        raise SystemExit("Upstream has modified tracked files")
    manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    if [p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] != [MATHLIB]:
        raise SystemExit("Unexpected upstream Mathlib revision")
    if read("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD") != MATHLIB:
        raise SystemExit("Installed Mathlib revision differs")
    v = read("lean", "--version")
    if "version 4.36.0," not in v:
        raise SystemExit("Expected Lean 4.36.0")
    print("Upstream", COMMIT, "\nMathlib", MATHLIB, "\n", v, flush=True)


def plan():
    paths = {"Ramsey": ROOT / "Ramsey.lean"}
    paths.update({"Ramsey." + p.stem: p for p in (ROOT / "Ramsey").glob("*.lean")})
    paths.update({p.stem: p for p in (ROOT / "external").glob("*.lean")})
    for m in ["Plain", "Target", "Direct"]:
        paths[m] = ROOT / "verification" / (m + ".lean")
    sources = {m: p.read_text(encoding="utf-8-sig") for m, p in paths.items()}
    deps = {}
    for m, code in sources.items():
        if re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe|axiom)\b", code):
            raise SystemExit("Unexpected proof shortcut or declaration in " + m)
        names = set(re.findall(r"^import (\S+)", code, flags=re.M))
        for dep in names - sources.keys():
            if not dep.startswith(("Mathlib.", "Lean.", "Std.", "EffectiveBGT.")) and dep != "Std":
                raise SystemExit("Unresolved import " + dep)
        deps[m] = names & sources.keys()
    if not {"IndependentBridge", "Ramsey.GuptaBridge"} <= deps["ApplyGupta"]:
        raise SystemExit("Missing bridge imports")
    if not {"ApplyGupta", "Ramsey", "Direct"} <= deps["Linked"]:
        raise SystemExit("Missing final imports")
    done, layers = set(), []
    while len(done) < len(deps):
        layer = sorted(m for m, ds in deps.items() if m not in done and ds <= done)
        if not layer:
            raise SystemExit("Cyclic imports")
        layers.append(layer)
        done.update(layer)
    return sources, layers


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--build-dir", type=Path, help="Keep objects in a new empty directory for replay")
    args = parser.parse_args()
    sources, layers = plan()
    print(f"Integration graph: {len(sources)} modules across {len(layers)} layers.", flush=True)
    if args.plan:
        print("Import validation only. No Lean proof was checked.")
        return
    check_env()
    libs = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    if not any((p/"EffectiveBGT/QuasipolyBGT.olean").exists() and
               (p/"EffectiveBGT/ProgressionSubgroup.olean").exists() for p in libs):
        raise SystemExit("Build the upstream imports first")
    if args.build_dir:
        args.build_dir = args.build_dir.resolve()
        args.build_dir.mkdir(parents=True, exist_ok=True)
        if any(args.build_dir.iterdir()):
            raise SystemExit("Build directory must be empty")
    with (nullcontext(args.build_dir) if args.build_dir else tempfile.TemporaryDirectory(prefix="ramsey-linked-")) as tmp:
        base = Path(tmp)
        shutil.copyfile("lean-toolchain", base/"lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [base, *libs])), LEAN_NUM_THREADS="2")
        exe = shutil.which("lean")
        def run(*cmd):
            p = subprocess.run(cmd, cwd=base, env=env, encoding="utf-8", stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            if p.returncode or "error:" in p.stdout or "sorryAx" in p.stdout:
                raise RuntimeError(f"{cmd!r} exit {p.returncode}\n{p.stdout}")
            return p.stdout
        def build(m):
            path = Path(m.replace(".", "/") + ".lean")
            (base/path).parent.mkdir(parents=True, exist_ok=True)
            (base/path).write_text(sources[m], encoding="utf-8")
            return run(exe, "-o", path.with_suffix(".olean"), path)
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for layer in layers:
                for m, out in zip(layer, pool.map(build, layer)):
                    if out.strip():
                        print(out.rstrip(), flush=True)
                    print("compiled", m, flush=True)
        shutil.copyfile(ROOT/"Audit.lean", base/"Audit.lean")
        print(run(exe, "Audit.lean"), flush=True)
        print("compiled Audit (exit 0)", flush=True)
        shutil.copyfile(ROOT/"verification/LinkedAudit.lean", base/"LinkedAudit.lean")
        print(run(exe, "LinkedAudit.lean"), flush=True)
        print("compiled LinkedAudit (exit 0)", flush=True)
        if args.replay:
            print(run("leanchecker", "--fresh", "-v", "Linked"))
        print("PASS: compiled the actual Gupta bridge and Ramsey.alon_symmetric in one environment.")


if __name__ == "__main__":
    main()
