# Ramsey Cayley graphs on the symmetric groups

[Paper (PDF)](paper/RamseySn.pdf) · [LaTeX](paper/RamseySn.tex) · [Formal statement](verification/Target.lean) · [Closed proof](external/Linked.lean) · [Verification](VERIFICATION.md)

**Research preprint · 17 December 2026**

Project coordinated by Bangzhu Li. See [contributions and scope](#contributions-and-scope) for AI use and review status.

## Result

Give each orbit of inversion on $S_n\setminus\{1\}$ an independent fair bit. An involution gets one bit. Distinct permutations $x,y$ are adjacent when the bit at $x^{-1}y$ is one. Write $\ell=\lfloor\log_2(n!)\rfloor$.

For every sufficiently large **fixed integer** $C$, let $m=C\ell$. For all sufficiently large $n$ depending on $C$, the probability that a clique or an independent set of size at least $m$ exists is at most

$$
4(m+3)\,2^{-\lfloor m/8\rfloor}.
$$

Consequently a single absolute constant $C_1$ works for every $n\ge 2$. Some undirected Cayley graph on $S_n$ has both clique number and independence number at most $C_1\ell$. This answers the symmetric-group case in [Schildkraut, Question 12.7](https://arxiv.org/abs/2512.15125). The result does not settle the problem for all finite groups.

## Read the proof

The counting problem is to describe many translates of one small set of permutations without paying for an entire permutation for every translate. The proof uses sampled differences and the action on letters to recover several centres together. An adaptive projection inequality bounds the number of possible tuples. The final probability argument counts either the target itself or a smaller witness.

1. Start with [Theorem 1.1](paper/RamseySn.pdf) and the [Mathlib-only definition](verification/Target.lean). The two conjuncts are the tail bound and existence.
2. Read [Plain.lean](verification/Plain.lean) for the equivalence between orbit bits and inversion-invariant functions.
3. Follow [Conclusion.lean](Ramsey/Conclusion.lean) back to the counting lemmas. The [proof guide](docs/PROOF.md) gives entry points by argument.
4. Inspect [IndependentBridge.lean](external/IndependentBridge.lean) and [ApplyGupta.lean](external/ApplyGupta.lean) for the use of [Gupta's structure theorem](https://arxiv.org/abs/2612.19666v2).

## Reproduce

The final declaration in [Linked.lean](external/Linked.lean) has no hypothesis.

```lean
theorem alon_symmetric : SymmetricRamseyTarget :=
  Plain.plain symmetric_groups
```

The [type audit](verification/ExactAudit.lean) inspects the declaration in namespace `Ramsey`. The only transitive axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The linked build uses Lean 4.36.0 and the pinned upstream Lake project. A clean Linux reproduction with Git, Bash, Python 3.10+ and elan starts at the repository root.

```sh
python3 scripts/verify.py
```

This fetches dependencies, builds the upstream imports, compiles the local modules, checks the exact type, exports the proof and invokes `leanchecker --from-export`. The upstream build is substantial. See [verification details](VERIFICATION.md) for a manual route, reuse of a pinned checkout, resource notes and the separate Lean 4.34 replay.

For a quick integrity check with Python and Node.js, run `python3 scripts/check.py`. It checks the release hashes, import graph, recorded evidence and finite tests. It does **not** check a Lean proof. The two GitHub workflows keep these checks separate. The expensive workflow is manual.

## Contributions and scope

Bangzhu Li coordinated the project and selected research directions. Li credits **GPT-6.3 Astra Pro** with discovering the new proof arguments, writing the paper and developing this project's Lean formalisation. The work used OpenAI's ChatGPT and Codex for proof search, counterexample searches and automated checks. The linked proof uses A. Gupta's independently developed [EffectiveBGT project](https://github.com/agupta/math/tree/2e68fdef246ac4b50fc6c8b9e72a158409d532f5/effective-approximate-groups/lean). The paper credits the relevant counting and projection methods.

The kernel checks concern the exact theorem above. The wider range in the paper's structural Theorem 1.2 has a written proof and only its required specialisation is formalised here. Independent human review and priority assessment remain open. No license for redistribution of the original project material is specified in this snapshot. Third-party dependencies retain their respective licenses.
