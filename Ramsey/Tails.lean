module

public import Ramsey.Aggregation
public import Ramsey.Sampling

@[expose] public section

/-!
# A finite dyadic budget for simultaneous sampling

Use normalized AM–GM to majorize the two exponential moments by powers
of two. Assign each constraint a bit budget. A Kraft bound on these
charges permits different scales for different classes of constraints.
-/

namespace Ramsey.Sampling

open Finset

private lemma two_values (a b : ℝ) (m n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (m : ℝ) * a + n * b ≤ m + n) : a ^ m * b ^ n ≤ 1 := by
  let f : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ a) (fun _ ↦ b)
  have hs : ∑ i, f i ≤ (univ : Finset (Fin m ⊕ Fin n)).card := by
    rw [Fintype.sum_sum_type]
    simpa [f] using h
  have hprod := Aggregation.normalized_amgm univ f
    (fun i _ ↦ by cases i; exact ha; exact hb) hs
  rw [Fintype.prod_sum_type] at hprod
  simpa [f] using hprod

/-- Two bits of slack bound the upper-tail contribution by one quarter. -/
theorem upper_quarter (d cap : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (h : 2 * p * d + 2 ≤ cap) :
    (1 + p) ^ d / 2 ^ cap ≤ 1 / 4 := by
  have hcap : 2 ≤ cap := by
    have : (2:ℝ) ≤ cap := by linarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) d)]
    exact_mod_cast this
  have hstep := two_values (1 + p) (1 / 2) d (cap - 2)
    (add_nonneg zero_le_one hp) (by norm_num) (by rw [Nat.cast_sub hcap]; norm_num; linarith)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by norm_num) _), one_mul] at hstep
  apply (div_le_iff₀ (pow_pos (by norm_num) _)).mpr
  nth_rw 1 [show cap = cap - 2 + 2 by omega]
  rw [pow_add]
  linarith

/-- Six copies of nine eighths pay for one bit. -/
theorem lower_dyadic (d k e : ℕ) (p : ℝ) (hp' : p ≤ 1)
    (h : 3 * ((k : ℝ) + e + 2) ≤ 2 * p * d) :
    2 ^ k * (1 - p / 2) ^ d ≤ (1 / 4 : ℝ) * (2 ^ e)⁻¹ := by
  have hbase : 0 ≤ 1 - p / 2 := by linarith
  have hstep := two_values (1 - p / 2) (9 / 8) d (6 * (k + e + 2)) hbase
    (by norm_num) (by push_cast; linarith)
  rw [pow_mul] at hstep
  have hpow : (1 - p / 2) ^ d * 2 ^ (k + e + 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ (9 / 8)^6) _)
      (pow_nonneg hbase d)).trans hstep
  rw [pow_add, pow_add] at hpow
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (by norm_num) _)]
  linarith

variable {G I : Type*} [DecidableEq G] [Fintype I]

/-- A single Bernoulli sample satisfying all demands. The same label may
appear in many constraint sets. The `bits` give a separate allowance to
each constraint, with one global Kraft bound. -/
theorem exists_sample_of_bits (U : Finset G) (T : I → Finset G)
    (hT : ∀ i, T i ⊆ U) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (cap : ℕ) (quota bits : I → ℕ)
    (hcap : 2 * p * U.card + 2 ≤ cap)
    (hbits : ∑ i, ((2 : ℝ) ^ bits i)⁻¹ ≤ 1)
    (hquota : ∀ i, 3 * ((quota i : ℝ) + bits i + 2) ≤ 2 * p * (T i).card) :
    ∃ S ⊆ U, S.card ≤ cap ∧ ∀ i, quota i ≤ (S ∩ T i).card := by
  apply exists_sample U T hT hp hp' cap quota
  have hs : (∑ i, 2 ^ quota i * (1 - p / 2) ^ (T i).card) ≤ 1 / 4 := by
    calc
      _ ≤ ∑ i, (1 / 4 : ℝ) * (2 ^ bits i)⁻¹ :=
        sum_le_sum fun i _ ↦ lower_dyadic _ _ _ p hp' (hquota i)
      _ ≤ _ := by
        rw [← mul_sum]
        simpa using mul_le_mul_of_nonneg_left hbits (by norm_num : (0 : ℝ) ≤ 1 / 4)
  linarith [upper_quarter U.card cap p hp hcap]

/-- Uniform bit allowance for one family of constraints. -/
theorem class_bits (e : ℕ) (h : Fintype.card I ≤ 2^e) :
    ∑ _i : I, ((2 : ℝ) ^ (e+1))⁻¹ ≤ 1 / 2 := by
  have h' : (Fintype.card I : ℝ) ≤ 2 ^ e := by exact_mod_cast h
  rw [sum_const, card_univ, nsmul_eq_mul, ← div_eq_mul_inv,
    div_le_iff₀ (pow_pos (by norm_num) _), pow_succ]
  linarith

/-- Use distinct cardinality estimates for the high and low families.
The quotas need not be constant within a family. -/
theorem exists_sample_two_classes {J : Type*} [Fintype J]
    (U : Finset G) (T : I ⊕ J → Finset G) (hT : ∀ i, T i ⊆ U)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (cap : ℕ) (quota : I ⊕ J → ℕ) (e₁ e₂ : ℕ)
    (hcap : 2 * p * U.card + 2 ≤ cap)
    (h₁ : Fintype.card I ≤ 2 ^ e₁) (h₂ : Fintype.card J ≤ 2 ^ e₂)
    (hq₁ : ∀ i, 3 * ((quota (.inl i) : ℝ) + e₁ + 3) ≤ 2 * p * (T (.inl i)).card)
    (hq₂ : ∀ j, 3 * ((quota (.inr j) : ℝ) + e₂ + 3) ≤ 2 * p * (T (.inr j)).card) :
    ∃ S ⊆ U, S.card ≤ cap ∧ ∀ i, quota i ≤ (S ∩ T i).card := by
  let bits : I ⊕ J → ℕ := Sum.elim (fun _ ↦ e₁ + 1) (fun _ ↦ e₂ + 1)
  apply exists_sample_of_bits U T hT hp hp' cap quota bits hcap
  · rw [Fintype.sum_sum_type]
    dsimp only [bits, Sum.elim_inl, Sum.elim_inr]
    linarith [class_bits e₁ h₁, class_bits e₂ h₂]
  · intro z
    cases z with
    | inl i =>
      dsimp [bits]
      push_cast
      linarith [hq₁ i]
    | inr j =>
      dsimp [bits]
      push_cast
      linarith [hq₂ j]


/-- High-weight demands are based on at least half of a fiber. Low-weight
demands are based on at least the full light block weight. The slack of
one in each quota permits rounding up to the next integer. -/
theorem exists_sample_for_fibers {J : Type*} [Fintype J]
    (U : Finset G) (T : I ⊕ J → Finset G) (hT : ∀ i, T i ⊆ U)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (cap : ℕ) (quota : I ⊕ J → ℕ) (e₁ e₂ : ℕ) (w : I → ℕ) (v : J → ℕ)
    (hcap : 2 * p * U.card + 2 ≤ cap)
    (h₁ : Fintype.card I ≤ 2 ^ e₁) (h₂ : Fintype.card J ≤ 2 ^ e₂)
    (hw : ∀ i, w i ≤ 2 * (T (.inl i)).card)
    (hv : ∀ j, v j ≤ (T (.inr j)).card)
    (ha : ∀ i, ((quota (.inl i)) : ℝ) ≤ p * w i / 4 + 1)
    (hb : ∀ j, ((quota (.inr j)) : ℝ) ≤ p * v j / 2 + 1)
    (hwmin : ∀ i, 12 * (e₁ : ℝ) + 48 ≤ p * w i)
    (hvmin : ∀ j, 6 * (e₂ : ℝ) + 24 ≤ p * v j) :
    ∃ S ⊆ U, S.card ≤ cap ∧ ∀ i, quota i ≤ (S ∩ T i).card := by
  apply exists_sample_two_classes U T hT hp hp' cap quota e₁ e₂ hcap h₁ h₂
  · intro i
    have hw' : (w i : ℝ) ≤ 2 * (T (.inl i)).card := by exact_mod_cast hw i
    linarith [mul_le_mul_of_nonneg_left hw' hp, ha i, hwmin i]
  · intro j
    have hv' : (v j : ℝ) ≤ (T (.inr j)).card := by exact_mod_cast hv j
    linarith [mul_le_mul_of_nonneg_left hv' hp, hb j, hvmin j]

end Ramsey.Sampling
