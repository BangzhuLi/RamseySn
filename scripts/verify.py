"""Rebuild the closed theorem with the pinned upstream Lake environment on Linux."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from link import COMMIT, ROOT, TOOL, check_env, plan

URL = "https://github.com/agupta/math.git"
SUBDIR = "effective-approximate-groups/lean"
IMPORT = re.compile(r"^(?:(?:private|public)\s+)?import\s+(?:all\s+)?(Mathlib\.[\w.]+)", re.M)


def run(cwd, *cmd, env=None, stdout=None):
    cmd = list(map(str, cmd))
    print("+", *cmd, flush=True)
    subprocess.run(cmd, cwd=cwd, env=env, stdout=stdout, check=True)


def after_build(base, replay):
    check_env()
    env = os.environ.copy()
    libs = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(base), *libs])
    env["LEAN_NUM_THREADS"] = "1"
    run(base, "lean", "-o", "LinkedAudit.olean", "LinkedAudit.lean", env=env)
    if replay:
        run(Path.cwd(), sys.executable, ROOT/"scripts/replay-linked.py", base, "--last-first")
        for m in ["EffectiveBGT.QuasipolyBGT", "EffectiveBGT.ProgressionSubgroup",
                  "ExactAudit", "LinkedAudit"]:
            run(base, "leanchecker", "-v", m, env=env)
    export = base/"theorem.export"
    with export.open("xb") as out:
        run(base, "leanexport", "Linked", "--", "Ramsey.alon_symmetric", env=env, stdout=out)
    run(base, "leanchecker", "--from-export", export, env=env)
    run(base, sys.executable, ROOT/"scripts/inspect-export.py", export, env=env)
    print("PASS closed theorem and proof dependency replay", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="existing pinned checkout, at the lean subdirectory")
    parser.add_argument("--work", type=Path, default=ROOT/".build", help="parent for a new build directory")
    parser.add_argument("--modules", action="store_true", help="also replay individual modules")
    parser.add_argument("--post", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O")
    if args.post:
        return after_build(args.post.resolve(), args.modules)
    if not sys.platform.startswith("linux"):
        raise SystemExit("The upstream reproduction procedure targets Linux. See VERIFICATION.md.")
    if (ROOT/"lean-toolchain").read_text().strip() != TOOL:
        raise SystemExit("Mismatched lean-toolchain")
    sources, layers = plan()
    if len(sources) != 68 or len(layers) != 18:
        raise SystemExit("Unexpected import plan")
    args.work.mkdir(exist_ok=True, parents=True)
    work = Path(tempfile.mkdtemp(prefix="ramsey-", dir=args.work.resolve()))
    print("Build directory", work, flush=True)
    if args.upstream:
        u = args.upstream.resolve()
    else:
        run(work, "git", "clone", "--no-checkout", "--filter=blob:none", URL, "math")
        run(work/"math", "git", "sparse-checkout", "set", SUBDIR)
        run(work/"math", "git", "checkout", "--detach", COMMIT)
        u = work/"math"/SUBDIR
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=u, text=True).strip()
    status = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no",
                                      "--", "."], cwd=u, text=True).strip()
    if head != COMMIT or status or (u/"lean-toolchain").read_text().strip() != TOOL:
        raise SystemExit("Need the unchanged upstream revision and toolchain")
    run(u, "lean", "--version")
    run(u, "lake", "env", "true")
    codes = list(sources.values()) + [p.read_text(encoding="utf-8") for p in (u/"EffectiveBGT").glob("*.lean")]
    imports = sorted({m for code in codes for m in IMPORT.findall(code)})
    run(u, "lake", "exe", "cache", "get", *imports)
    run(u, "lake", "build", "EffectiveBGT.QuasipolyBGT", "EffectiveBGT.ProgressionSubgroup")
    objects = work/"objects"
    run(u, "lake", "env", sys.executable, ROOT/"scripts/link.py", "--jobs", "1", "--build-dir", objects)
    run(u, "lake", "env", "bash", ROOT/"scripts/exact-linked-audit.sh", objects)
    run(u, "lake", "env", sys.executable, Path(__file__).resolve(), "--post", objects,
        *(["--modules"] if args.modules else []))
    print("Proof export", objects/"theorem.export", flush=True)


if __name__ == "__main__":
    main()
