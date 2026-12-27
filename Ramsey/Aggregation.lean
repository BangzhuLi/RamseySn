module

public import Ramsey.Adaptive
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting by adaptive projections

This file gives the aggregation step of adaptive Shearer in multiplicative
form. A local message determines both its coordinate set and the symbols
on that set. The messages may depend on the whole sample. A Kraft weight
is charged for the *whole* message, including the chosen set.

The proof uses only finite sums and products. It first bounds one weighted
message by grouping samples by their message. A normalized AM–GM inequality
converts this to a product bound. The product over all messages then
rearranges by coordinates, so the pointwise covering condition applies.
-/

namespace Ramsey.Aggregation

open Finset

variable {ι : Type*}

/-- Nonnegativity of a finite product of real numbers. -/
lemma prod_nonneg_real (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact mul_nonneg (h _ (mem_insert_self ..)) (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- Monotonicity for products with nonnegative real factors. -/
lemma prod_mono_real (s : Finset ι) {f g : ι → ℝ}
    (h : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hf : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ h i (mem_insert_of_mem hi)
    have hab := hle a (mem_insert_self ..)
    exact mul_le_mul hab (ih hf (fun i hi ↦ hle i (mem_insert_of_mem hi)))
      (prod_nonneg_real _ _ hf) ((h a (mem_insert_self ..)).trans hab)

/-- Normalized AM–GM with one extra factor. If the distinguished factor
and a remaining factor are on opposite sides of one, replacing them by
their product decreases the sum by at least one. -/
private lemma normalize_aux (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (a : ℝ) (ha : 0 ≤ a)
    (hs : a + ∑ i ∈ s, f i ≤ 1 + s.card) :
    a * ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hsmall : a ≤ 1 ∧ ∀ i ∈ s, f i ≤ 1
    · have hp : ∏ i ∈ s, f i ≤ 1 := by
        simpa using prod_mono_real s (g := fun _ ↦ 1) hf hsmall.2
      simpa using mul_le_mul hsmall.1 hp (prod_nonneg_real s f hf) zero_le_one
    obtain ⟨i, hi, hpair⟩ : ∃ i ∈ s, a * f i + 1 ≤ a + f i := by
      by_cases ha' : a ≤ 1
      · have hn : ¬∀ i ∈ s, f i ≤ 1 := fun h ↦ hsmall ⟨ha', h⟩
        push Not at hn
        obtain ⟨i, hi, hi'⟩ := hn
        exact ⟨i, hi, by nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hi'.le)]⟩
      · have hlt : ∑ i ∈ s, f i < ∑ _i ∈ s, (1 : ℝ) := by
          simpa using (show ∑ i ∈ s, f i < (s.card : ℝ) by linarith)
        obtain ⟨i, hi, hi'⟩ := exists_lt_of_sum_lt hlt
        have hmul := mul_nonneg (sub_nonneg.mpr (le_of_not_ge ha')) (sub_nonneg.mpr hi'.le)
        exact ⟨i, hi, by nlinarith⟩
    have hcard : ((s.erase i).card : ℝ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one hi
    rw [← prod_erase_mul s f hi, mul_comm _ (f i), ← mul_assoc]
    apply ih _ (erase_ssubset hi) (fun j hj ↦ hf j (mem_of_mem_erase hj)) _ (mul_nonneg ha (hf i hi))
    linarith [sum_erase_add s f hi]

/-- If a finite family of nonnegative reals has mean at most one, its
product is at most one. The empty family is allowed. -/
theorem normalized_amgm (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i ≤ s.card) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using normalize_aux s f hf 1 zero_le_one (by linarith)

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

/-- A single Kraft-weighted message. No independence between the selector
and the sample is assumed. The fiber inequality is the input from the
prefix argument. -/
theorem one_message {C : Type*} [Fintype C] [DecidableEq C]
    (c : Ω → ℕ → ℝ) (r : Ω → C) (T : C → Finset ℕ) (w : C → ℝ)
    (hc : ∀ x i, 1 ≤ c x i) (hw : ∀ b, 0 ≤ w b) (hk : ∑ b, w b ≤ 1)
    (hf : ∀ b, (∑ x with r x = b, ∏ i ∈ T b, c x i) ≤ Fintype.card Ω) :
    ∏ x, (w (r x) * ∏ i ∈ T (r x), c x i) ≤ 1 := by
  apply normalized_amgm
  · exact fun x _ ↦ mul_nonneg (hw _) (prod_nonneg_real _ _ fun i _ ↦ zero_le_one.trans (hc x i))
  · rw [← sum_fiberwise univ r, card_univ]
    calc
      _ = ∑ b, w b * ∑ x with r x = b, ∏ i ∈ T b, c x i := by
        apply sum_congr rfl
        intro b _
        rw [mul_sum]
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ ≤ ∑ b, w b * (Fintype.card Ω : ℝ) :=
        sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hf b) (hw b)
      _ ≤ _ := by
        rw [← sum_mul]
        simpa using mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))

/-- Count each coordinate in the product as often as it is selected. -/
theorem cover_product (d m : ℕ) (c : ℕ → ℝ) (S : A → Finset ℕ)
    (hc : ∀ i, 1 ≤ c i) (hs : ∀ a, S a ⊆ range d)
    (hcov : ∀ i < d, m ≤ #{a | i ∈ S a}) :
    (∏ i ∈ range d, c i) ^ m ≤ ∏ a, ∏ i ∈ S a, c i := by
  calc
    _ = ∏ i ∈ range d, c i ^ m := (prod_pow _ _ _).symm
    _ ≤ ∏ i ∈ range d, c i ^ #{a | i ∈ S a} :=
      prod_mono_real _ (fun i _ ↦ pow_nonneg (zero_le_one.trans (hc i)) _)
        (fun i hi ↦ pow_le_pow_right₀ (hc i) (hcov i (mem_range.mp hi)))
    _ = ∏ i ∈ range d, ∏ a, if i ∈ S a then c i else 1 := by
      apply prod_congr rfl
      intro i _
      rw [← prod_filter (fun a ↦ i ∈ S a) (fun _ ↦ c i), prod_const]
    _ = _ := by
      rw [prod_comm]
      apply prod_congr rfl
      intro a _
      rw [← prod_filter (fun i ↦ i ∈ S a) c]
      have heq : (range d).filter (fun i ↦ i ∈ S a) = S a := by
        ext i
        exact mem_filter.trans ⟨And.right, fun hi ↦ ⟨hs a hi, hi⟩⟩
      rw [heq]

variable {R : A → Type*} [∀ a, Fintype (R a)] [∀ a, DecidableEq (R a)]

/-- Adaptive Shearer in exact finite form. Even without a pointwise budget,
the *total* binary message length over all samples controls cardinality.
This is the average-length statement with both sides exponentiated. -/
theorem adaptive_shearer_total {V : Type*} (d m : ℕ)
    (v : Ω → ℕ → V) (r : ∀ a, Ω → R a) (T : ∀ a, R a → Finset ℕ)
    (len : ∀ a, R a → ℕ)
    (hv : ∀ x y, (∀ i < d, v x i = v y i) → x = y)
    (hs : ∀ a x, T a (r a x) ⊆ range d)
    (hcov : ∀ x i, i < d → m ≤ #{a | i ∈ T a (r a x)})
    (hdec : ∀ a x y, r a x = r a y → ∀ i ∈ T a (r a x), v x i = v y i)
    (hk : ∀ a, (∑ b, ((2 : ℝ) ^ len a b)⁻¹) ≤ 1) :
    ((Fintype.card Ω) ^ m) ^ Fintype.card Ω ≤ 2 ^ (∑ x, ∑ a, len a (r a x)) := by
  let c := Adaptive.cost v
  let w : ∀ a, R a → ℝ := fun a b ↦ ((2 : ℝ) ^ len a b)⁻¹
  let mass : A → Ω → ℝ := fun a x ↦ w a (r a x) * ∏ i ∈ T a (r a x), c x i
  have hc : ∀ x i, 1 ≤ c x i := Adaptive.one_le_cost v
  have hw : ∀ a b, 0 ≤ w a b :=
    fun _ _ ↦ inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  have hm : ∀ a x, 0 ≤ mass a x := fun a x ↦
    mul_nonneg (hw a _) (prod_nonneg_real _ _ fun i _ ↦ zero_le_one.trans (hc x i))
  have hlocal : ∀ a, ∏ x, mass a x ≤ 1 := by
    intro a
    apply one_message c (r a) (T a) (w a) hc (hw a) (hk a)
    intro b
    apply Adaptive.fiber_bound
    intro x hx y hy i hi
    have hxb := (mem_filter.mp hx).2
    have hyb := (mem_filter.mp hy).2
    exact hdec a x y (hxb.trans hyb.symm) i (by rwa [hxb])
  have hall : (∏ x, ∏ a, mass a x) ≤ 1 := by
    rw [prod_comm]
    simpa using prod_mono_real univ (f := fun a ↦ ∏ x, mass a x) (g := fun _ ↦ 1)
      (fun a _ ↦ prod_nonneg_real _ _ (fun x _ ↦ hm a x)) (fun a _ ↦ hlocal a)
  have hpoint : ∀ x, (Fintype.card Ω : ℝ) ^ m ≤
      (2 : ℝ) ^ (∑ a, len a (r a x)) * ∏ a, mass a x := by
    intro x
    have hp := cover_product d m (c x) (fun a ↦ T a (r a x)) (hc x)
      (fun a ↦ hs a x) (hcov x)
    have hcard : ∏ i ∈ range d, c x i = Fintype.card Ω := Adaptive.prod_cost v hv x
    rw [hcard] at hp
    dsimp only [mass, w]
    rw [prod_mul_distrib, prod_inv_distrib, prod_pow_eq_pow_sum, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
    exact hp
  have hmain : ((Fintype.card Ω : ℝ) ^ m) ^ Fintype.card Ω ≤
      (2 : ℝ) ^ (∑ x, ∑ a, len a (r a x)) := by
    calc
      _ = ∏ _x : Ω, (Fintype.card Ω : ℝ) ^ m := by rw [prod_const, card_univ]
      _ ≤ ∏ x, ((2 : ℝ) ^ (∑ a, len a (r a x)) * ∏ a, mass a x) :=
        prod_mono_real _ (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _) (fun x _ ↦ hpoint x)
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum]
        simpa using mul_le_mul_of_nonneg_left hall
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (∑ x, ∑ a, len a (r a x)))
  exact_mod_cast hmain

/-- If the combined binary code length is at most `K` on every sample,
and each coordinate is revealed at least `m` times on that sample, then
the sample space has at most `2^K` ordered `m`-tuples. -/
theorem adaptive_shearer {V : Type*} (d m K : ℕ)
    (v : Ω → ℕ → V) (r : ∀ a, Ω → R a) (T : ∀ a, R a → Finset ℕ)
    (len : ∀ a, R a → ℕ)
    (hv : ∀ x y, (∀ i < d, v x i = v y i) → x = y)
    (hs : ∀ a x, T a (r a x) ⊆ range d)
    (hcov : ∀ x i, i < d → m ≤ #{a | i ∈ T a (r a x)})
    (hdec : ∀ a x y, r a x = r a y → ∀ i ∈ T a (r a x), v x i = v y i)
    (hk : ∀ a, (∑ b, ((2 : ℝ) ^ len a b)⁻¹) ≤ 1)
    (hb : ∀ x, (∑ a, len a (r a x)) ≤ K) :
    (Fintype.card Ω) ^ m ≤ 2 ^ K := by
  by_cases hn : Fintype.card Ω = 0
  · rw [hn]
    cases m with
    | zero => simpa using (show 1 ≤ (2 : ℕ) ^ K from Nat.one_le_pow _ _ (by decide))
    | succ m => simp
  apply le_of_pow_le_pow_left₀ hn (Nat.zero_le _)
  refine (adaptive_shearer_total d m v r T len hv hs hcov hdec hk).trans ?_
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by decide)
  have hsum : ∑ x, ∑ a, len a (r a x) ≤ ∑ _x : Ω, K := sum_le_sum fun x _ ↦ hb x
  simpa [mul_comm] using hsum

end Ramsey.Aggregation
