module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One Bernoulli sample meeting many overlap requirements

All probabilities are finite sums over subsets of a given universe. For each
constraint the moment with base one half bounds its lower tail. The moment
with base two bounds the sample size. Constraints may overlap arbitrarily.
-/

open Finset
noncomputable section
namespace Ramsey.Sampling

variable {G I : Type*} [DecidableEq G]

/-- Mass of a particular subset under independent inclusion with probability `p`. -/
def mass (U : Finset G) (p : ℝ) (S : Finset G) : ℝ :=
  p ^ S.card * (1 - p) ^ (U \ S).card

theorem mass_nonneg (U : Finset G) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset G) :
    0 ≤ mass U p S :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

/-- The probability generating polynomial of the number of hits on `T`. -/
theorem moment {U T : Finset G} (hT : T ⊆ U) (p r : ℝ) :
    (∑ S ∈ U.powerset, mass U p S * r ^ (S ∩ T).card) = (p * r + (1 - p)) ^ T.card := by
  let f (x : G) := p * (if x ∈ T then r else 1)
  let g (_ : G) := 1 - p
  have hfac (S : Finset G) :
      (∏ x ∈ S, f x) = p ^ S.card * r ^ (S ∩ T).card := by
    unfold f
    rw [prod_mul_distrib, prod_const, prod_ite_mem S T (fun _ => r), prod_const]
  have hterm (x : G) :
      f x + g x = (if x ∈ T then p * r + (1 - p) else 1) := by
    unfold f g
    by_cases hx : x ∈ T
    · simp [hx]
    · simp [hx]
  calc
    (∑ S ∈ U.powerset, mass U p S * r ^ (S ∩ T).card) =
        ∑ S ∈ U.powerset, (∏ x ∈ S, f x) * ∏ x ∈ U \ S, g x := by
      apply sum_congr rfl
      intro S _
      rw [hfac]
      unfold g mass
      rw [prod_const, mul_right_comm]
    _ = ∏ x ∈ U, (f x + g x) := (prod_add f g U).symm
    _ = (p * r + (1 - p)) ^ T.card := by
      simp only [hterm]
      rw [prod_ite_mem U T (fun _ => p * r + (1 - p)), inter_eq_right.mpr hT, prod_const]

theorem mass_sum (U : Finset G) (p : ℝ) : (∑ S ∈ U.powerset, mass U p S) = 1 := by
  simpa using moment (Subset.rfl : U ⊆ U) p 1

/-- Lower tail bound, including the endpoint `k`. -/
theorem lower_tail {U T : Finset G} (hT : T ⊆ U) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (k : ℕ) :
    (∑ S ∈ U.powerset, if (S ∩ T).card ≤ k then mass U p S else 0) ≤
      2 ^ k * (1 - p / 2) ^ T.card := by
  have hm := moment hT p (2⁻¹)
  rw [show p * 2⁻¹ + (1 - p) = 1 - p / 2 by ring] at hm
  rw [← hm, mul_sum]
  apply sum_le_sum
  intro S _
  have hw := mass_nonneg U hp hp' S
  have ha : 0 < (2 : ℝ) := zero_lt_two
  have hn : 0 ≤ (2 : ℝ)⁻¹ := (inv_pos.mpr ha).le
  split
  · next h =>
      have hb := pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) h
      calc
        mass U p S = 2 ^ (S ∩ T).card *
            (mass U p S * (2 : ℝ)⁻¹ ^ (S ∩ T).card) := by
          rw [inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_pos ha _).ne', mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right hb (mul_nonneg hw (pow_nonneg hn _))
  · exact mul_nonneg (pow_nonneg ha.le _) (mul_nonneg hw (pow_nonneg hn _))

/-- Upper tail bound on total sample size, including the endpoint `k`. -/
theorem upper_tail (U : Finset G) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) :
    (∑ S ∈ U.powerset, if k ≤ S.card then mass U p S else 0) ≤
      (1 + p) ^ U.card / 2 ^ k := by
  have ha : 0 < (2 : ℝ) := zero_lt_two
  have hm := moment (Subset.rfl : U ⊆ U) p 2
  rw [show p * 2 + (1 - p) = 1 + p by ring] at hm
  rw [← hm, le_div_iff₀ (pow_pos ha _), sum_mul]
  apply sum_le_sum
  intro S hS
  rw [inter_eq_left.mpr (mem_powerset.mp hS)]
  have hw := mass_nonneg U hp hp' S
  split
  · next h => exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two h) hw
  · rw [zero_mul]
    exact mul_nonneg hw (pow_nonneg ha.le _)

/-- Simultaneous sampling. Index all required cuts and rows by `I`, with
their admissible labels in `T i`. The dyadic moment budget is sufficient for
one sample to satisfy every quota at once while respecting the global cap. -/
theorem exists_sample [Fintype I] (U : Finset G) (T : I → Finset G)
    (hT : ∀ i, T i ⊆ U) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (cap : ℕ) (quota : I → ℕ)
    (budget : (1 + p) ^ U.card / 2 ^ cap +
      (∑ i, 2 ^ quota i * (1 - p / 2) ^ (T i).card) < 1) :
    ∃ S ⊆ U, S.card ≤ cap ∧ ∀ i, quota i ≤ (S ∩ T i).card := by
  classical
  let big (S : Finset G) := if cap ≤ S.card then mass U p S else 0
  let small (i : I) (S : Finset G) :=
    if (S ∩ T i).card ≤ quota i then mass U p S else 0
  by_contra hnone
  have hbad (S : Finset G) (hS : S ∈ U.powerset) :
      mass U p S ≤ big S + ∑ i, small i S := by
    have hw := mass_nonneg U hp hp' S
    have hs (i : I) (_ : i ∈ (univ : Finset I)) : 0 ≤ small i S := by
      unfold small
      split
      · exact hw
      · exact le_rfl
    by_cases h : cap ≤ S.card
    · have heq : big S = mass U p S := ite_eq_left h
      rw [heq]
      exact le_add_of_nonneg_right (sum_nonneg hs)
    · have hex : ∃ i, (S ∩ T i).card ≤ quota i := by
        by_contra h'
        apply hnone
        refine ⟨S, mem_powerset.mp hS, (lt_of_not_ge h).le, ?_⟩
        intro i
        exact (lt_of_not_ge (fun hi => h' ⟨i, hi⟩)).le
      obtain ⟨i, hi⟩ := hex
      have heq : big S = 0 := ite_eq_right h
      rw [heq, zero_add]
      have hei : small i S = mass U p S := ite_eq_left hi
      rw [← hei]
      exact single_le_sum hs (mem_univ i)
  have hsum := sum_le_sum hbad
  rw [mass_sum, sum_add_distrib, sum_comm (s := U.powerset) (t := univ)] at hsum
  have hu := upper_tail U hp hp' cap
  have hl := sum_le_sum (s := (univ : Finset I))
    (fun i _ => lower_tail (hT i) hp hp' (quota i))
  exact (not_le_of_gt budget) (hsum.trans (add_le_add hu hl))


/-- In the directed-difference application each constraint supplies its own
base point and target set. Cut constraints use one base point on the smaller
side and the opposite side as targets. Row constraints use the row centre
as the base point. The allowed predicate can include other labels as well. -/
theorem directed_sample [Group G] [Fintype I]
    (A U : Finset G) (hU : ∀ a ∈ A, ∀ c ∈ A, a⁻¹ * c ∈ U)
    (base : I → G) (targets : I → Finset G)
    (hbase : ∀ i, base i ∈ A) (htargets : ∀ i, targets i ⊆ A)
    (allowed : I → G → Prop) [∀ i, DecidablePred (allowed i)]
    (hallowed : ∀ i, ∀ c ∈ targets i, allowed i ((base i)⁻¹ * c))
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (cap : ℕ) (quota : I → ℕ)
    (budget : (1 + p) ^ U.card / 2 ^ cap +
      (∑ i, 2 ^ quota i * (1 - p / 2) ^ (targets i).card) < 1) :
    ∃ S ⊆ U, S.card ≤ cap ∧ ∀ i, quota i ≤ (S.filter (allowed i)).card := by
  let T (i : I) := (targets i).image fun c => (base i)⁻¹ * c
  have ht (i : I) : T i ⊆ U := by
    intro g h
    obtain ⟨c, hc, rfl⟩ := mem_image.mp h
    exact hU _ (hbase i) c (htargets i hc)
  have hcard (i : I) : (T i).card = (targets i).card :=
    card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  obtain ⟨S, hS, hcap, hs⟩ := exists_sample U T ht hp hp' cap quota
    (by simpa only [hcard] using budget)
  refine ⟨S, hS, hcap, fun i => (hs i).trans (card_le_card ?_)⟩
  intro g hg
  obtain ⟨hgs, hgt⟩ := mem_inter.mp hg
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hgt
  exact mem_filter.mpr ⟨hgs, hallowed i c hc⟩

end Ramsey.Sampling
