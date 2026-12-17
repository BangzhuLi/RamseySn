#!/usr/bin/env python3
"""Run in pinned upstream lake env after link.py --build-dir DIR.
Each module uses a separate single-CPU checker process; log real exit codes.
Use --fresh for separate full import-closure replay of Linked."""
import argparse, os, pathlib, subprocess, sys
from link import check_env, plan

p=argparse.ArgumentParser()
p.add_argument("build_dir", type=pathlib.Path)
p.add_argument("--fresh", action="store_true")
p.add_argument("--last-first", action="store_true")
args=p.parse_args()
check_env()
base=args.build_dir.resolve()
env=dict(os.environ, LEAN_PATH=str(base)+os.pathsep+os.environ["LEAN_PATH"], LEAN_NUM_THREADS="1")
_, layers=plan()
modules=[m for layer in layers for m in layer]
if args.last_first:
    modules.reverse()
if args.fresh:
    modules=["Linked"]
codes=[]
for m in modules:
    cmd=["leanchecker", "-v", *(["--fresh"] if args.fresh else []), m]
    # Non-fresh checker treats Ramsey as a prefix; other 67 names are exact.
    # Ramsey is replayed separately by the closure invocation by default.
    if m=="Ramsey" and not args.fresh:
        print("skip Ramsey prefix (not an exact single module selector)", flush=True)
        continue
    print("RUN", *cmd, flush=True)
    rc=subprocess.run(cmd, cwd=base, env=env).returncode
    print("EXIT", m, rc, flush=True)
    codes.append(rc)
sys.exit(1 if any(codes) else 0)
