module

public import Ramsey.Reduction
public import Ramsey.ScalesBounds

@[expose] public section

/-!
# From the external growth estimates and a finite packet lemma to all layers

This file proves that the exponent constant for containers can be fixed
before selecting C. Neither the existence of small group models nor the
quantitative word-box theorem is asserted unconditionally here.
-/

namespace Ramsey.Scales
open Ramsey.Transfer Ramsey.Reduction Ramsey.Words Ramsey.Kernels
set_option autoImplicit false

/-- A finite choice of abstract kernel models and a quantitative word-box
theorem. The constants c,d bound both input estimates. -/
structure ClassicalInput (n j c d : ℕ) where
  numTypes : ℕ
  model : Fin numTypes → Type
  [group : ∀ i, Group (model i)]
  [finite : ∀ i, Fintype (model i)]
  types : ∀ F : Subgroup (Sym n), Nat.card F ≤ n^2 →
    ∃ i, Nonempty (model i ≃* F)
  sizes : ∀ i, Fintype.card (model i) ≤ n^2
  count : numTypes ≤ 2^(c*(tau n)^3)
  rank : ℕ
  mult : ℕ
  pos : 1 ≤ mult
  rank_bound : rank ≤ c * (tau j)^d
  mult_bound : mult ≤ 2^(c * (tau j)^d)
  structureInput : StructureInput (Sym n) (129*j^10) rank mult

/-- The enlarged cutoff is used in the route avoiding the full proper-colour
count. -/
def Supply (M : ℕ) : Prop :=
  ∃ a C₀ : ℕ, ∀ C ≥ C₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j : ℕ,
    1 ≤ j → j ≤ M * tee n → 0 < C * ell n ∧ Nonempty (Layer n (C * ell n) j a)

/-- From a single index-counting statement and the paper's two external
estimates, it remains to build packets under explicit finite conditions. -/
theorem many_layers {M : ℕ} (hcut : M ≤ 128)
    (index : ∀ (F : Type) [Group F] [Fintype F], IndexBound F (Fintype.card F))
    (h : ∃ c d N : ℕ, ∀ n ≥ N, ∀ j ≥ 1, j ≤ M * tee n → Nonempty (ClassicalInput n j c d))
    (packets : ∀ {n m j s r : ℕ}, Ready n m j s r →
      ∀ D : Finset (Sym n), D.card ≤ (n^2)^2 → JointPackets n m j s D) :
    Supply M := by
  obtain ⟨c,d,N,h⟩ := h
  obtain ⟨R,hR⟩ := polylog_linear c d
  obtain ⟨T,hT⟩ := polylog (K := c) (D := 3)
  obtain ⟨Q,hQ⟩ := bandLog_quartic c d
  refine ⟨exponent R, 1, fun C hC => ?_⟩
  obtain ⟨P,hP⟩ := size_eventually C
  refine ⟨N+T+Q+P+C+2^256+16, fun n hn j hj hjt => ?_⟩
  have hn16 : 16 ≤ n := by omega
  have hτ : 256 ≤ tau n := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^256 ≤ n)
    unfold tau
    omega
  have hnℓ : n ≤ ell n := by
    have := ell_lower hn16
    have := Nat.mul_le_mul_left n (by omega : 8 ≤ tau n)
    omega
  obtain ⟨u⟩ := h n (by omega) j hj hjt
  have hjw := hjt.trans (Nat.mul_le_mul_right _ hcut)
  let _ := u.group
  let _ := u.finite
  have ht : u.numTypes ≤ 2^ell n :=
    u.count.trans (Nat.pow_le_pow_right (by decide) ((hT n (by omega)).trans hnℓ))
  have hr : u.rank ≤ R*j := u.rank_bound.trans (hR j hj)
  have hx := ready hC (by omega : C ≤ n) hn16 hτ (hQ n (by omega))
    hj hjw u.pos u.mult_bound
  refine ⟨Nat.mul_pos hC (by omega), ⟨{
    rank := u.rank
    mult := u.mult
    size := n^2
    indexBase := n^2
    numTypes := u.numTypes
    model := u.model
    group := u.group
    finite := u.finite
    types := u.types
    sizes := u.sizes
    index := ?_
    structureInput := u.structureInput
    sizeOK := hP n (by omega) j hjw
    cost := dictionary_cost hn16 hnℓ hj hr ht
    packets := packets hx }⟩⟩
  intro i v
  exact (index (u.model i) v).trans (Nat.pow_le_pow_left (u.sizes i) v)

/-- Specialisation to the original layer cutoff. -/
theorem layerSupply
    (index : ∀ (F : Type) [Group F] [Fintype F], IndexBound F (Fintype.card F))
    (h : ∃ c d N : ℕ, ∀ n ≥ N, ∀ j ≥ 1, j ≤ tee n → Nonempty (ClassicalInput n j c d))
    (packets : ∀ {n m j s r : ℕ}, Ready n m j s r →
      ∀ D : Finset (Sym n), D.card ≤ (n^2)^2 → JointPackets n m j s D) :
    LayerSupply := by
  have h' : ∃ c d N : ℕ, ∀ n ≥ N, ∀ j ≥ 1, j ≤ 1 * tee n →
      Nonempty (ClassicalInput n j c d) := by simpa only [one_mul] using h
  simpa only [Supply, LayerSupply, one_mul] using
    (many_layers (M := 1) (by decide) index h' packets)

end Ramsey.Scales
