# Ramsey Cayley graphs on the symmetric groups

This branch supplies a self-contained statement and a linked proof of
[Theorem 1.1](https://hexagonmath.org/2612.03640v3). The [original release](https://github.com/BangzhuLi/RamseySn/tree/d9a822b158765e80ed6d68c14fdb698ea3370957)
contains the paper, computational checks and earlier kernel reports.

## The two assertions

Write L = ⌊log₂(n!)⌋. Assign independent fair bits to inversion orbits in
the nonidentity elements of Sₙ. An involution receives a single bit. Two
distinct permutations x and y are adjacent exactly when the bit of x⁻¹y is
one. Monochromatic sets are cliques or independent sets.

* For every sufficiently large fixed integer C and all sufficiently large n
  depending on C, the probability of a monochromatic set of size at least
  m = CL is at most 4(m+3) 2^(−⌊m/8⌋).
* There exists one positive integer K such that for every n ≥ 2 some such
  graph has clique number and independence number at most KL.

This answers the symmetric-group case of Schildkraut's Question 12.7.
The larger range of the container estimate in Theorem 1.2 and an extension
to arbitrary finite groups lie outside the statement.

## What to check

1. [Challenge.lean](Challenge.lean) uses only Mathlib. Compare the order
   of quantifiers and the two finite cardinalities. Taking the uniform law
   on symmetric Boolean functions gives exactly one bit per orbit.
2. [Solution.lean](Solution.lean) states the same proposition directly.
   [Plain.lean](Plain.lean) relates the finite counts to the internal model.
   [Ramsey/Conclusion.lean](Ramsey/Conclusion.lean) reduces the result to a
   word-box input. [ApplyGupta.lean](ApplyGupta.lean) discharges it using
   [IndependentBridge.lean](IndependentBridge.lean) and A. Gupta's
   [EffectiveBGT](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/effective-approximate-groups/lean).
3. With Lean 4.36.0, run `lake exe cache get`, then `lake build Challenge Solution`.
   The two modules must be loaded separately. The declared statement in
   Challenge has an intentional placeholder. The Solution proof has none.
   [comparator.json](comparator.json) selects the single conjunction and the
   three permitted standard axioms. The GitHub workflow invokes Palomar's
   full reusable preflight at a fixed commit.

## Authorship and review

Bangzhu Li coordinated this project. He credits GPT-6.3 Astra Pro with the
new proof arguments, writing and project-specific Lean code. ChatGPT and
Codex supported the work. Codex prepared this port of the original sources.
Li checked the problem and main statement. The full argument has not been
independently reviewed by a human to our knowledge. Earlier kernel checks
apply to the original release. See [the disclosure](formalization.yaml).

## Attribution and licence

© 2026 Bangzhu Li. The author's Lean code and documentation on this branch
are distributed under [CC BY-NC 4.0](LICENSE). Papers and third-party
dependencies retain their own licences.

The 202 files under [EffectiveBGT/](EffectiveBGT/) are unmodified
Lean sources from A. Gupta’s *The quantitative structure of approximate
groups* at the revision linked above. They are distributed under
[Apache 2.0](LICENSE-EffectiveBGT). They are built inside this Lake
project so the verifier can put their build outputs in the project build
directory. No part of this dependency is imported by Challenge.
