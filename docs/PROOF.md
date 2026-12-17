# Reading the formal proof

Read the theorem from the outside in. Files in the main proof live in [Ramsey](../Ramsey). The table lists entry points, and imports in each file give the detailed dependency graph.

| Question | Start here | What to check |
|---|---|---|
| What is the theorem? | [Target](../verification/Target.lean), [Linked](../external/Linked.lean) | $C_0$ precedes $C$, $n_0$ may depend on $C$, and the existence constant precedes $n$. |
| Which random object is counted? | [Plain](../verification/Plain.lean), [Precise](../Ramsey/Precise.lean) | A bijection preserves all colourings and bad colourings. Involutions have singleton orbits. |
| How is existence obtained? | [Transfer](../Ramsey/Transfer.lean), [Conclusion](../Ramsey/Conclusion.lean) | Use a tail below one and enlarge a single constant for the remaining finite degrees. |
| Which count pays for which event? | [ScalesCounts](../Ramsey/ScalesCounts.lean), [ScalesTransfer](../Ramsey/ScalesTransfer.lean), [Tails](../Ramsey/Tails.lean) | Select small witnesses for bounded doubling, count inside containers at intermediate doubling and use the ambient estimate at large doubling. |
| Where do the containers come from? | [Tight](../Ramsey/Tight.lean), [Joint](../Ramsey/Joint.lean), [Assembly](../Ramsey/Assembly.lean) | Count families fixed before sampling the colouring. Track sizes uniformly across layers. |
| How are the costs shared? | [Adaptive](../Ramsey/Adaptive.lean), [Kraft](../Ramsey/Kraft.lean), [Decoder](../Ramsey/Decoder.lean) | Account for the public description and reconstruct projected coordinates without access to the unknown target. |
| What happens to heavy and light fibres? | [Sampling](../Ramsey/Sampling.lean), [Merging](../Ramsey/Merging.lean), [HighTrace](../Ramsey/HighTrace.lean), [LowRun](../Ramsey/LowRun.lean) | The sample is shared. Local choices must be recoverable and their costs charged. |
| How many small subgroups and dictionaries occur? | [Model](../Ramsey/Model.lean), [Kernels](../Ramsey/Kernels.lean), [Words](../Ramsey/Words.lean) | Count labelled actions and subgroup extensions, then signed words. Appendix B describes the specialised count. |
| What is the external mathematical input? | [IndependentBridge](../external/IndependentBridge.lean), [GuptaBridge](../Ramsey/GuptaBridge.lean), [ApplyGupta](../external/ApplyGupta.lean) | The word-box proof uses `BGT.theorem11Quasipoly`. The bridge uses the actual theorem with both signs sharing each occurrence budget. |

## Three useful distinctions

**Differences.** The graph uses $x^{-1}y$. The popular products in Section 2 use $ab^{-1}$. The equality $ab^{-1}=cd^{-1}$ is equivalent to $c^{-1}a=d^{-1}b$. This relates the second moments without commuting factors. Left translation preserves $A^{-1}A$.

**Probabilities.** With at least two vertices and $q$ nonidentity inversion orbits in $A^{-1}A$, the exact probability of either monochromatic outcome is $2^{1-q}$. The union bound does not assume independence between different sets. In [Target](../verification/Target.lean), multiplying by the positive cardinality of the sample space clears the denominator. The constant-zero function proves nonemptiness.

**Implication and closed proof.** [Direct](../verification/Direct.lean) and `Ramsey.main` accept a word-box proof as a parameter. The final theorem uses `Ramsey.Gupta.linked_global_word_box` to supply it. A list of axioms alone would not detect a remaining explicit parameter. [ExactAudit](../verification/ExactAudit.lean) checks the theorem kind and the syntactic type as well.

## Related work

The argument develops techniques from [Conlon, Fox, Pham and Yepremyan](https://arxiv.org/abs/2412.21194) and uses [Gupta](https://arxiv.org/abs/2612.19666v2) for structure. The two finite counting estimates used for the probability bound have proofs within the project. The [paper](../paper/RamseySn.pdf) gives the detailed references and discusses the wider container statement.
