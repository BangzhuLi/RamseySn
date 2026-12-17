# Cross-version replay of the proof export

This supplementary test used a locally built reader and the Lean 4.34 kernel on Windows. It loaded no project objects into the checking environment. The same export was checked by the official 4.36 checker in the original Linux run.

## Input

The archived gzip has 59,837,731 bytes. Its SHA-256 is `9c759c7cc510966829785c41b79d0cced794b3fcc9b3a5e077b7ab8a7b1b28f6`.

The decompressed export has 292,597,582 bytes and 5,486,773 JSONL rows. Its SHA-256 is `2d96b2d4f9baac1d557a81da5c02816525e1552eef004fa0601b307e378200fd`.

Generate an export using [the canonical instructions](../VERIFICATION.md). The original proof object is a separate archival artifact. The supplementary encoder intentionally accepts only the recorded uncompressed digest. A fresh export can differ, for instance in declaration order. In that case verify it directly with `leanchecker --from-export` in the original toolchain. A hash mismatch alone gives no verdict on a newly compiled proof.

## How the reader works

[encode.py](encode.py) reads all expression, level and name nodes in order. It checks the serial indices, safe declaration tags, the three axiom names, the exact target constant in the last theorem and the input hash. It translates this particular 3.1.0 export to a compact binary stream. Use only output from a successful encoder run.

[Replay.lean](Replay.lean) reconstructs expressions, declarations and proof bodies. It submits each declaration to `Kernel.Environment.addDeclCore` starting at `mkEmptyEnvironment 0`. The kernel constructs recursors and constructors from the inductive declarations and installs the quotient primitive once. Four quotient entries in the export thus correspond to one kernel submission. The result includes 29,635 theorems, 8,758 definitions, 911 inductive blocks, two opaque declarations, three axioms and one quotient submission.

The final check requires a theorem with no level parameters and the constant `SymmetricRamseyTarget` as its type. The optional comparison then loads a separate Mathlib reference and compares the three axiom types and the definition of the target. Definitional equality is tested in the reference environment. This comparison does not independently authenticate every upstream definition. The decoder is specialised to the fixed input and is not a general-purpose validator of untrusted binary files.

## Procedure

Use the toolchain pinned in this subdirectory. A POSIX command sequence for the checked input is below. Use a previously unused output path.

```bash
set -euo pipefail
cd replay
out=$(mktemp -d)
python3 encode.py /absolute/path/to/theorem.export "$out/proof.bin"
lean -c "$out/Replay.c" Replay.lean
leanc -O2 -o "$out/Replay" "$out/Replay.c"
"$out/Replay" "$out/proof.bin"
```

For the optional comparison, stay in the same shell and subdirectory. Build the reference separately with Lean 4.34 and its matching Mathlib. The explicit sysroot lets the native executable locate the standard library.

```bash
lake exe cache get
cp ../verification/Target.lean "$out/Target.lean"
export LEAN_SYSROOT="$(lean --print-prefix)"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cp lean-toolchain "$out/lean-toolchain"
(cd "$out" && lean -o Target.olean Target.lean)
"$out/Replay" "$out/proof.bin" --compare
```

The [recorded comparison](../evidence/replay-compare.txt) succeeded. The following negative control works solely on a new copy of this fixed binary stream. It sets the proof reference to the type reference, leaving the type and all preceding declarations intact.

```bash
python3 - "$out" <<'PY'
import pathlib, struct, sys
d = pathlib.Path(sys.argv[1])
s = (d / "proof.bin").read_bytes()
assert struct.unpack("<B6IB", s[-26:]) == (21,241999,5203532,0,5203535,1,241999,0)
with (d / "negative.bin").open("xb") as out:
    out.write(s[:-13] + struct.pack("<I", 5203532) + s[-9:])
PY
if "$out/Replay" "$out/negative.bin" > "$out/negative.txt" 2>&1
then
  echo "Unexpected acceptance"
  exit 1
fi
grep 'Ramsey.alon_symmetric: (kernel) declaration type mismatch' "$out/negative.txt"
```

The expected [failure](../evidence/negative.txt) is specific to the altered final proof. The 4.34 check and the original 4.36 replay share the Lean kernel codebase.
