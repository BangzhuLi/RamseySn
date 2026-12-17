# Verification record and reproduction

The public statement is [verification/Target.lean](verification/Target.lean). It imports only Mathlib. The linked proof is [external/Linked.lean](external/Linked.lean). The relevant declaration is

```lean
Ramsey.alon_symmetric : SymmetricRamseyTarget
```

Its type has no parameters. The applied structure theorem is proved in the pinned dependency. In contrast, `Ramsey.direct` and `Ramsey.main` are intermediate implications. Checking only their transitive axioms would leave the explicit parameter unresolved.

## What ran

| Check | Observation | Evidence |
|---|---|---|
| Lean 4.36.0 joint compilation on Linux | 68 modules in 18 layers, then the project and linked audits. The audit saw 1,226 theorem declarations including generated ones. | [Build](evidence/link-serial.txt) |
| Exact assertion | The declaration is a theorem. Its type expression equals the constant `SymmetricRamseyTarget`. The theorem and the actual Gupta proof have only the three standard axioms listed below. | [Exact check](evidence/exact-audit.txt) |
| Individual official replays | 67 module checks and four further checks exited successfully. The import-only `Ramsey.lean` compiled and was skipped as a replay prefix. | [Modules](evidence/replay-modules.txt) · [Extra](evidence/replay-extra.txt) |
| Full dependencies of this theorem | Lean 4.36 exported the declaration with its proof. The default kernel accepted that export from an empty environment. | [Export](evidence/export-structure.txt) · [Verdict](evidence/export-replay.txt) |
| Separate Windows build with Lean 4.34.0 | Fresh compilation of the 62-module core, 1,247 audited theorem declarations including generated ones, separate target and conditional implication. Fresh import-environment replay of `Direct` passed. | [Core](evidence/core-check.txt) · [Goal](evidence/goal-check.txt) · [Direct](evidence/goal-replay.txt) |
| Separate check of the **closed proof** | The archived JSONL was decoded independently. Lean 4.34 accepted 39,310 declaration submissions from trust level zero. The target body compared definitionally equal in the separately compiled reference environment. All three axiom types matched. | [Encoding](evidence/encode.txt) · [Replay](evidence/replay-compare.txt) |
| Negative control | Replacing just the final proof reference by its type expression in a disposable copy caused rejection at `Ramsey.alon_symmetric`, after 39,309 accepted declarations. | [Expected failure](evidence/negative.txt) |

The axiom set is `propext`, `Classical.choice` and `Quot.sound`. The declaration counts in the core audit include version-dependent generated declarations. They are different from counts in a transitive proof export. Neither an axiom list nor a declaration count by itself certifies the statement.

The two successful kernel runs use **different releases of the official Lean kernel**. The extra `lean4lean` attempt stopped at an incompatible object header. No independently implemented kernel is claimed. An optional `leanchecker --fresh Linked` run over the entire imported environment was interrupted with exit 130. This includes many results outside the theorem's proof dependency closure. The export replay for the theorem itself finished successfully.

The first two-worker compilation lost a process to SIGKILL. A fresh serial run passed. The latter reused the compiled pinned upstream project and Mathlib cache, with fresh local objects. A second full build from the 4.36 source checkout was unavailable on the Windows verification host. The new wrapper and hosted workflows have not been exercised on GitHub. The evidence records the output from the underlying checks. Text logs use LF line endings and omit trailing spaces. Logs can be edited and should serve as a guide to reproduction.

## Pinned inputs

| Component | Revision |
|---|---|
| Lean 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| [Gupta, EffectiveBGT](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/effective-approximate-groups/lean) | `2e68fdef246ac4b50fc6c8b9e72a158409d532f5` |
| Mathlib for the joint build | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Lean 4.34.0 for the supplementary replay | `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b` |
| Mathlib for the independent reference | `5ed2965256430c3649e86755f9576b54eca72435` |

The release includes the actual sources staged for the 4.36 build, including its three audits. The compiler staging step normalised CRLF to LF in 43 files. Two auxiliary Lean audit files have historical mixed line endings preserved by Git attributes. The project also retains the standalone source `verification/CheckBridgeType.lean`, which is outside the linked build. No precompiled Lean objects, upstream source tree, private archive or proof export are bundled.

## One-command reproduction

Use a Linux host with Git, Bash, elan, Python 3.10+, network access and space for Mathlib and the upstream project. From this repository run

```sh
python3 scripts/verify.py
```

The command creates a fresh directory below `.build/`. It fetches a pinned upstream checkout, requests a Mathlib cache for the imported modules, builds the two upstream roots, then runs the linked proof, the exact audit and the checked export. It prints the path of the resulting `theorem.export`. The export alone is about 293 MB. To reuse a trusted, clean checkout and add individual replays, run

```sh
python3 scripts/verify.py --upstream /absolute/path/to/math/effective-approximate-groups/lean --modules
```

The default uses one local compilation worker. Upstream Lake parallelism and host limits can still affect the build. On a constrained host, limit CPU affinity to available cores. Keep the output of each toolchain in a separate directory. The repository uses upstream Lake for the joint build. A root-level `lake build` is not the verification command.

## Manual Linux procedure

The following route shows the underlying audit commands. It requests the full Mathlib cache and can use more disk space than the wrapper. Begin at the repository root, with the Lean 4.36 distribution providing `leanexport` and `leanchecker`.

```bash
set -euo pipefail
project="$PWD"
work=$(mktemp -d)
objects="$work/objects"
git clone https://github.com/agupta/math.git "$work/math"
cd "$work/math"
git checkout --detach 2e68fdef246ac4b50fc6c8b9e72a158409d532f5
cd effective-approximate-groups/lean
lean --version
lake exe cache get
lake build EffectiveBGT.QuasipolyBGT EffectiveBGT.ProgressionSubgroup
lake env python3 "$project/scripts/link.py" --jobs 1 --build-dir "$objects"
lake env bash "$project/scripts/exact-linked-audit.sh" "$objects"
lake env python3 "$project/scripts/replay-linked.py" "$objects" --last-first
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  export LEAN_NUM_THREADS=1
  cd "$1"
  lean -o LinkedAudit.olean LinkedAudit.lean
  for m in EffectiveBGT.QuasipolyBGT EffectiveBGT.ProgressionSubgroup ExactAudit LinkedAudit
  do
    leanchecker -v "$m"
  done
  leanexport Linked -- Ramsey.alon_symmetric > theorem.export
  leanchecker --from-export theorem.export
' _ "$objects"
python3 "$project/scripts/inspect-export.py" "$objects/theorem.export"
```

The last Python program is a structural inspection. The command immediately before it is the kernel check. For the optional cross-version replay and a negative test see [replay/README.md](replay/README.md).

## Integrity and paper

Run `python3 scripts/check.py` with Node.js available. This checks SHA-256, the import plan, the internal consistency of the recorded logs and two finite regressions. The orbit test enumerates every inversion-invariant colouring for $S_2,S_3,S_4$ and every vertex set of sizes two through four when available. The decoder test uses finite examples. Neither establishes the asymptotic estimate.

Build the [paper](paper/RamseySn.tex) with `cd paper` followed by `tectonic RamseySn.tex`. References are embedded. The checked-in PDF was typeset with Tectonic. PDF byte hashes may vary with the TeX environment. `SHA256SUMS` covers the released files except itself. If maintaining a fork, regenerate the manifest after intentional changes and identify any new evidence separately from these historical runs.
