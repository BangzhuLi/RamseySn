module

public import Ramsey.ScalesReduction
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# The quantitative forms of the external inputs

The order-h model list encodes an upper bound on the number of group
isomorphism types of order h. It need not choose a canonical representative.
The word-box premise uses the two rank and covering exponents of Gupta v2.
No large powers involving these exponents are evaluated by computation.
-/

namespace Ramsey.Scales
open Ramsey.Transfer Ramsey.Reduction Ramsey.Words Ramsey.Kernels Finset
set_option autoImplicit false

/-- A list of abstract groups for one order only. Empty lists are allowed. -/
structure Models (h k : ℕ) where
  count : ℕ
  groupType : Fin count → Type
  [group : ∀ i, Group (groupType i)]
  [finite : ∀ i, Fintype (groupType i)]
  orders : ∀ i, Fintype.card (groupType i) = h
  bound : count ≤ 2^(k*(tau h)^3)
  represents : ∀ (F : Type) [Group F] [Finite F], Nat.card F = h →
    ∃ i, Nonempty (groupType i ≃* F)

/-- Group enumeration by exact order. -/
def NeumannInput : Prop := ∃ k : ℕ, ∀ h : ℕ, Nonempty (Models h k)

/-- Integer-valued parameter used in the word-box bound. -/
def guptaU (K : ℕ) := max (2^32) (Nat.clog 2 (max 2 K))

/-- The structure premise restricted to symmetric groups.
The larger ambient theorem can be specialised to this type. -/
def BoxInput (a b : ℕ) : Prop :=
  ∀ (n K : ℕ), 1 ≤ K → StructureInput (Sym n) K (guptaU K ^ a) (2^(guptaU K ^ b))

/-- The specific exponents of the external word-box statement. -/
def GuptaInput := BoxInput 11560000 23120000

theorem guptaU_le (j : ℕ) : guptaU (129 * j^10) ≤ 2^32 * tau j := by
  have ht : 2 ≤ tau j := by unfold tau; omega
  apply max_le
  · exact Nat.le_mul_of_pos_right _ (by omega)
  apply Nat.clog_le_of_le_pow
  apply max_le
  · exact (show 2 ≤ (2:ℕ)^1 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 2^8 * (2 ^ tau j)^10 := Nat.mul_le_mul
      (by decide) (Nat.pow_le_pow_left (lt_pow_tau _).le _)
    _ = 2^(8+tau j*10) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem gupta_power {a b j : ℕ} (hab : a ≤ b) :
    guptaU (129*j^10) ^ a ≤ (2^32)^b * (tau j)^b := by
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left (guptaU_le j) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (Nat.pow_pos (by decide))
      (by unfold tau; omega)) hab)

private theorem models_count {n k : ℕ} (L : ∀ h, Models h k) :
    Fintype.card ((h : Fin (n^2+1)) × Fin (L h.val).count) ≤
      2^((3 + k*27)*(tau n)^3) := by
  have ht : 2 ≤ tau n := by unfold tau; omega
  have hp : n^2 ≤ 2^(tau n*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (lt_pow_tau n).le _
  have hw : n^2 + 1 ≤ 2^(3*tau n) := by
    have hq : 0 < (2:ℕ)^(tau n * 2) := Nat.pow_pos (by decide)
    have hh : n^2 + 1 ≤ 2^(tau n*2+1) := by rw [pow_succ 2]; omega
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hlog (h : Fin (n^2+1)) : tau h.val ≤ 3 * tau n := by
    have hle : h.val ≤ 2^(tau n*2) := (show h.val ≤ n^2 from Nat.le_of_lt_succ h.isLt).trans hp
    have := Nat.log_mono_right (b := 2) hle
    rw [Nat.log_pow (by decide)] at this
    change Nat.log 2 h.val + 2 ≤ _
    omega
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _h : Fin (n^2+1), 2^(k*(3*tau n)^3) := by
      refine sum_le_sum ?_
      intro h _
      rw [Fintype.card_fin]
      exact (L h.val).bound.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (hlog h) _)))
    _ = (n^2+1) * 2^(k*(3*tau n)^3) := by simp
    _ ≤ 2^(3*tau n) * 2^(k*(3*tau n)^3) := Nat.mul_le_mul_right _ hw
    _ ≤ 2^((3+k*27)*(tau n)^3) := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have ht3 : tau n ≤ (tau n)^3 := by
        exact (pow_one (tau n)).symm.le.trans
          (Nat.pow_le_pow_right (by omega) (by decide))
      nlinarith

theorem input_of_models {a b k n j : ℕ} (L : ∀ h, Models h k)
    (g : BoxInput a b) (hj : 1 ≤ j) :
    Nonempty (ClassicalInput n j (3 + k*27 + (2^32)^(a+b)) (a+b)) := by
  classical
  let I := (h : Fin (n^2+1)) × Fin (L h.val).count
  let ty (x : I) := (L x.1.val).groupType x.2
  let e := (Fintype.equivFin I).symm
  have hsize (i : I) : @Fintype.card (ty i) ((L i.1.val).finite i.2) ≤ n^2 :=
    ((L i.1.val).orders i.2).le.trans (Nat.le_of_lt_succ i.1.isLt)
  have h₁ : (2^32)^(a+b) ≤ 3 + k*27 + (2^32)^(a+b) := Nat.le_add_left _ _
  have h₂ : 3 + k*27 ≤ 3 + k*27 + (2^32)^(a+b) := Nat.le_add_right _ _
  refine ⟨{
    numTypes := Fintype.card I
    model := fun i => ty (e i)
    group := fun i => (L (e i).1.val).group (e i).2
    finite := fun i => (L (e i).1.val).finite (e i).2
    types := ?_
    sizes := fun i => hsize (e i)
    count := (models_count L).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ h₂))
    rank := guptaU (129*j^10)^a
    mult := 2^(guptaU (129*j^10)^b)
    pos := Nat.pow_pos (by decide)
    rank_bound := (gupta_power (Nat.le_add_right a b)).trans (Nat.mul_le_mul_right _ h₁)
    mult_bound := Nat.pow_le_pow_right (by decide)
      ((gupta_power (Nat.le_add_left b a)).trans (Nat.mul_le_mul_right _ h₁))
    structureInput := g n _ (Nat.mul_pos (by decide) (Nat.pow_pos hj)) }⟩
  intro F hF
  let h : Fin (n^2+1) := ⟨Nat.card F, Nat.lt_succ_of_le hF⟩
  obtain ⟨i,hi⟩ := (L h.val).represents F rfl
  let x : I := ⟨h,i⟩
  refine ⟨e.symm x, ?_⟩
  have hrep (y : I) : y = x →
      @Nonempty (@MulEquiv (ty y) F (L y.1.val |>.group y.2).toMul inferInstance) := by
    rintro rfl
    exact hi
  exact hrep _ (e.apply_symm_apply x)

theorem external_estimates (neumann : NeumannInput) (gupta : GuptaInput) :
    ∃ c d N : ℕ, ∀ n ≥ N, ∀ j ≥ 1, j ≤ tee n → Nonempty (ClassicalInput n j c d) := by
  obtain ⟨k,hk⟩ := neumann
  let L h := Classical.choice (hk h)
  exact ⟨_, _, 0, fun _ _ _ hj _ => input_of_models L gupta hj⟩

/-- The numerical and uniformity conditions of every layer are discharged.
The only remaining project-specific argument here is the packet construction. -/
theorem supply_of_inputs
    (index : ∀ (F : Type) [Group F] [Fintype F], IndexBound F (Fintype.card F))
    (neumann : NeumannInput) (gupta : GuptaInput)
    (packets : ∀ {n m j s r : ℕ}, Ready n m j s r →
      ∀ D : Finset (Sym n), D.card ≤ (n^2)^2 → JointPackets n m j s D) :
    LayerSupply :=
  layerSupply index (external_estimates neumann gupta) packets

theorem wide_inputs
    (index : ∀ (F : Type) [Group F] [Fintype F], IndexBound F (Fintype.card F))
    (neumann : NeumannInput) (gupta : GuptaInput)
    (packets : ∀ {n m j s r : ℕ}, Ready n m j s r →
      ∀ D : Finset (Sym n), D.card ≤ (n^2)^2 → JointPackets n m j s D) :
    Supply 128 := by
  obtain ⟨k,hk⟩ := neumann
  let L h := Classical.choice (hk h)
  exact many_layers (le_refl 128) index
    ⟨_, _, 0, fun _ _ _ hj _ => input_of_models L gupta hj⟩ packets

end Ramsey.Scales
