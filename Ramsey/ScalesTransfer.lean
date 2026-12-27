module

public import Ramsey.ScalesCounts
public import Ramsey.Local
public import Ramsey.ProperLarge
public import Ramsey.Tree
public import Ramsey.Index

@[expose] public section

/-!
# The two finite counting inputs and the complete transfer

The proper-colour counting theorem is absent from the hypotheses. The
counting arguments here concern sets of group elements directly.
-/

namespace Ramsey.Scales
open Ramsey.Transfer Ramsey.Reduction Ramsey.Kernels Finset
set_option autoImplicit false

theorem local_estimate : LocalEstimate := by
  intro G _ _ Y b k L hk hL hb hb'
  exact Ramsey.Local.local_count Y b k L hk hL hb hb'

theorem global_estimate : GlobalEstimate := by
  apply global_of_tree
  intro G _ _ Y m k hm hk
  refine Ramsey.Tree.count Y m k (10000*(k+Nat.log 2 m+1)) (by omega) ?_
  intro A hA
  obtain ⟨_,he,hd⟩ := mem_batch.mp hA
  rw [← he] at hm hd ⊢
  exact Ramsey.Proper.large A k hm hk hd

theorem all_indices (F : Type) [Group F] [Fintype F] :
    IndexBound F (Fintype.card F) := by
  rw [← Nat.card_eq_fintype_card]
  exact index_bound F

/-- The explicit rate claimed in the paper, in terms of the exact integer
counts of colourings. -/
theorem explicit (neumann : NeumannInput) (gupta : GuptaInput)
    (packets : ∀ {n m j s r : ℕ}, Ready n m j s r →
      ∀ D : Finset (Sym n), D.card ≤ (n^2)^2 → JointPackets n m j s D) :
    ExponentialTail :=
  exponential local_estimate global_estimate (wide_inputs all_indices neumann gupta packets)

/-- The two finite counts, index enumeration, uniform exponent estimate and
the random-to-deterministic implication are all discharged here. -/
theorem main (neumann : NeumannInput) (gupta : GuptaInput)
    (packets : ∀ {n m j s r : ℕ}, Ready n m j s r →
      ∀ D : Finset (Sym n), D.card ≤ (n^2)^2 → JointPackets n m j s D) :
    HighProbability ∧ GraphBound := by
  have h := (explicit neumann gupta packets).high_probability
  exact ⟨h, graph_of_tail h⟩

end Ramsey.Scales
