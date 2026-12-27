module

public import Ramsey.Kernels
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Counting subgroups by index via redundant generating tuples

For a subgroup H of a finite group G of size h, construct a tuple of length
d = floor(log₂ h), growing its generated subgroup greedily. Until H is reached,
at least half the elements of H are available and the generated subgroup doubles.
Subsequently all of H is available. As distinct H have disjoint sets of generating
tuples, the number of subgroups of index v is at most (2v)^d ≤ h^v.
-/

namespace Ramsey.Kernels

open Finset Subgroup
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {F : Type*} [Group F] [Fintype F]

def elems (H : Subgroup F) : Finset F := (H : Set F).toFinset

private theorem elems_card (H : Subgroup F) : (elems H).card = Nat.card H := by
  rw [elems, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  rfl

private theorem doubles {U H : Subgroup F} (h : U < H) :
    2 * Nat.card U ≤ Nat.card H := by
  have hlt : Nat.card U < Nat.card H := by
    rw [← elems_card, ← elems_card]
    exact Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr
      (SetLike.coe_ssubset_coe.mpr h))
  obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le h.le
  have hc2 : 2 ≤ c := by
    by_contra! nh
    rw [hc] at hlt
    exact hlt.not_ge ((Nat.mul_le_mul_left _ (show c ≤ 1 by omega)).trans_eq (mul_one _))
  rw [hc, mul_comm]
  exact Nat.mul_le_mul_left _ hc2

omit [Fintype F] in
def generated {d : ℕ} (t : Fin d → F) : Subgroup F :=
  Subgroup.closure (Set.range t)

def choices (U H : Subgroup F) : Finset F :=
  if U = H then elems H else elems H \ elems U

private theorem choices_card {U H : Subgroup F} (h : U ≤ H) :
    Nat.card H ≤ 2 * (choices U H).card := by
  unfold choices
  split
  · rw [elems_card]
    omega
  · next hne =>
    have hd := doubles (lt_of_le_of_ne h hne)
    have hsub : elems U ⊆ elems H :=
      Set.toFinset_subset_toFinset.mpr (SetLike.coe_subset_coe.mpr h)
    have hs := card_sdiff_add_card_eq_card hsub
    rw [elems_card, elems_card] at hs
    omega

omit [Fintype F] in
def push {d : ℕ} (t : Fin d → F) (a : F) : Fin (d+1) → F :=
  Fin.cons (α := fun _ => F) a t

private theorem extend_good {d : ℕ} {t : Fin d → F} {a : F} {H : Subgroup F}
    (h : generated t ≤ H) (hd : generated t = H ∨ 2 ^ d ≤ Nat.card (generated t))
    (ha : a ∈ choices (generated t) H) :
    generated (push t a) ≤ H ∧
    (generated (push t a) = H ∨ 2 ^ (d+1) ≤ Nat.card (generated (push t a))) := by
  have haH : a ∈ H := by
    unfold choices at ha
    split at ha
    · exact Set.mem_toFinset.mp ha
    · exact Set.mem_toFinset.mp (mem_sdiff.mp ha).1
  have hi : generated t ≤ generated (push t a) := by
    apply Subgroup.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.succ, by simp [push]⟩
  have hu : generated (push t a) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => simpa [push] using haH
    | succ i =>
      have hti : t i ∈ H := h (Subgroup.subset_closure (Set.mem_range_self i))
      simpa [push] using hti
  refine ⟨hu, ?_⟩
  by_cases he : generated t = H
  · exact Or.inl (le_antisymm hu (he ▸ hi))
  have ha' : a ∉ generated t := by
    rw [choices, ite_eq_right he] at ha
    intro hmem
    exact (mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr hmem)
  have ht : generated t < generated (push t a) := by
    refine lt_of_le_not_ge hi fun hb => ha' (hb ?_)
    exact Subgroup.subset_closure ⟨0, by simp [push]⟩
  right
  rw [pow_succ, mul_comm]
  exact (Nat.mul_le_mul_left _ (hd.resolve_left he)).trans (doubles ht)

private theorem good_tuples (H : Subgroup F) (d : ℕ) :
    ∃ T : Finset (Fin d → F),
      Nat.card H ^ d ≤ 2 ^ d * T.card ∧
      ∀ t ∈ T, generated t ≤ H ∧
        (generated t = H ∨ 2 ^ d ≤ Nat.card (generated t)) := by
  induction d with
  | zero =>
    refine ⟨{Fin.elim0}, by simp, ?_⟩
    intro t _
    refine ⟨(Subgroup.closure_le H).mpr ?_, Or.inr ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact Fin.elim0 i
    · rw [pow_zero]
      exact Nat.card_pos
  | succ d ih =>
    obtain ⟨T,hT,hg⟩ := ih
    let extn (t : Fin d → F) := (choices (generated t) H).image (push t)
    have hsep : (T : Set (Fin d → F)).PairwiseDisjoint extn := by
      intro t _ u _ hne
      apply disjoint_left.mpr
      intro z ht hu
      obtain ⟨a,_,rfl⟩ := mem_image.mp ht
      obtain ⟨b,_,he⟩ := mem_image.mp hu
      apply hne
      funext i
      simpa [push] using congrFun he.symm i.succ
    refine ⟨T.biUnion extn, ?_, ?_⟩
    · have hl : T.card * Nat.card H ≤ 2 * (T.biUnion extn).card := by
        rw [card_biUnion hsep, Finset.mul_sum, ← Finset.sum_const_nat
          (s := T) (f := fun _ => Nat.card H) (fun _ _ => rfl)]
        apply sum_le_sum
        intro t ht
        have hinj : Function.Injective (push t) := by
          intro a b e
          simpa [push] using congrFun e 0
        unfold extn
        rw [card_image_of_injective _ hinj]
        exact choices_card (hg t ht).1
      rw [pow_succ, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_right _ hT).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hl)
    · intro z hz
      obtain ⟨t,ht,he⟩ := mem_biUnion.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact extend_good (hg t ht).1 (hg t ht).2 ha

/-- A lower bound on the number of generating tuples of a fixed length.
The factor of two per coordinate avoids division and rounding. -/
theorem many_generators (H : Subgroup F) (d : ℕ) (hd : Nat.card F < 2^(d+1)) :
    ∃ T : Finset (Fin d → F),
      Nat.card H ^ d ≤ 2 ^ d * T.card ∧
      ∀ t ∈ T, Subgroup.closure (Set.range t) = H := by
  obtain ⟨T,hT,hg⟩ := good_tuples H d
  refine ⟨T,hT,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := hg t ht
  change generated t = H
  by_contra he
  have hh := doubles (lt_of_le_of_ne h₁ he)
  have hu := Nat.card_le_card_of_injective H.subtype H.subtype_injective
  rw [pow_succ, mul_comm] at hd
  exact hd.not_ge ((Nat.mul_le_mul_left 2 (h₂.resolve_left he)).trans (hh.trans hu))

/-- The redundant-generator argument in its sharper form. -/
theorem num_index_le (F : Type*) [Group F] [Fintype F] (v : ℕ) :
    Nat.card {H : Subgroup F // H.index = v} ≤
      (2*v)^(Nat.log 2 (Nat.card F)) := by
  classical
  let d := Nat.log 2 (Nat.card F)
  let X := {H : Subgroup F // H.index = v}
  let : Finite (Subgroup F) := Finite.of_injective
    (fun H : Subgroup F => (H : Set F)) (fun _ _ e => SetLike.coe_injective e)
  let : Fintype X := Fintype.ofFinite _
  have hd : Nat.card F < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have family (H : X) := many_generators H.val d hd
  choose T hT hg using family
  have hsep : ((univ : Finset X) : Set X).PairwiseDisjoint T := by
    intro A _ B _ hne
    apply disjoint_left.mpr
    exact fun z ha hb => hne (Subtype.ext ((hg A z ha).symm.trans (hg B z hb)))
  have hi (H : X) : Nat.card F ^ d ≤ (2*v)^d * (T H).card := by
    rw [← H.val.card_mul_index, H.property, mul_pow, mul_pow]
    calc
      _ ≤ (2 ^ d * (T H).card) * v ^ d := Nat.mul_le_mul_right _ (hT H)
      _ = _ := by rw [mul_assoc, mul_comm (T H).card, mul_assoc]
  have hu : (∑ H, (T H).card) ≤ Nat.card F ^ d := by
    rw [← card_biUnion hsep]
    apply (card_le_univ _).trans
    rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos (α := F)) d)
  calc
    _ = ∑ _H : X, Nat.card F ^ d := by
      rw [sum_const_nat (fun _ _ => rfl), card_univ]
      change Nat.card X * _ = _
      rw [Nat.card_eq_fintype_card]
    _ ≤ ∑ H : X, (2*v)^d * (T H).card := sum_le_sum fun H _ => hi H
    _ = (2*v)^d * (∑ H, (T H).card) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hu

private theorem twice_le_two_pow (v : ℕ) : 2*v ≤ 2^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    cases v with
    | zero => decide
    | succ v => rw [pow_succ]; omega

/-- Every finite group has at most |F|^v subgroups of index v. -/
theorem index_bound (F : Type*) [Group F] [Fintype F] :
    IndexBound F (Nat.card F) := by
  intro v
  calc
    _ ≤ (2*v)^Nat.log 2 (Nat.card F) := num_index_le F v
    _ ≤ (2^v)^Nat.log 2 (Nat.card F) := Nat.pow_le_pow_left (twice_le_two_pow v) _
    _ = (2^Nat.log 2 (Nat.card F))^v := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 Nat.card_pos.ne') _

/-- An arbitrary common size cap suffices for the subgroup-index parameter. -/
theorem index_bound_of_card_le {B : ℕ} (h : Fintype.card F ≤ B) : IndexBound F B := by
  intro v
  exact (index_bound F v).trans (Nat.pow_le_pow_left
    ((Nat.card_eq_fintype_card (α := F)).trans_le h) v)

end
end Ramsey.Kernels
