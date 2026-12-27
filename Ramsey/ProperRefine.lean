module

public import Ramsey.Proper
public import Ramsey.Transfer

@[expose] public section

/-!
# Refining directed differences into balanced colours

For each label g, divide the rows in which g occurs into consecutive
blocks of size floor(|A|/k). Use the block number as the extra colour.
-/

namespace Ramsey.Proper
open Finset Ramsey.Transfer
open scoped Classical
set_option autoImplicit false

variable {G : Type} [Group G] [DecidableEq G]

theorem refine_diff (A : Finset G) (k : ℕ) (hk : 1 ≤ k) (hka : k ≤ A.card)
    (hd : (diff A).card ≤ k*A.card) :
    ∃ f : G → G → G × ℕ, Balanced A f k ∧ ∀ x y, (f x y).1 = x⁻¹*y := by
  classical
  let b := A.card / k
  have hb : 0 < b := (Nat.one_le_div_iff hk).mpr hka
  let rows (g : G) := A.filter fun x => x*g ∈ A
  let rank (g x : G) := if h : x ∈ rows g then
      ((Fintype.equivFin ↥(rows g)) ⟨x,h⟩).val else 0
  have hinj (g : G) : Set.InjOn (rank g) ↑(rows g) := by
    intro x hx y hy he
    change x ∈ rows g at hx
    change y ∈ rows g at hy
    simp only [rank, dite_eq_left hx, dite_eq_left hy] at he
    exact congrArg Subtype.val ((Fintype.equivFin ↥(rows g)).injective (Fin.ext he))
  have hlt (g x : G) (hx : x ∈ rows g) : rank g x < (rows g).card := by
    have h := ((Fintype.equivFin ↥(rows g)) ⟨x,hx⟩).isLt
    simpa only [rank, dite_eq_left hx, Fintype.card_coe] using h
  let f (x y : G) := (x⁻¹*y, rank (x⁻¹*y) x / b)
  have fi (x y : G) : (f x y).1 = x⁻¹*y := rfl
  have fp (g : G) (i : ℕ) (x : G) (hx : x ∈ A) (he : (g,i) ∈ A.image (f x)) :
      x ∈ rows g ∧ rank g x / b = i := by
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    have hf : x⁻¹ * y = g := congrArg Prod.fst he
    subst g
    refine ⟨mem_filter.mpr ⟨hx, ?_⟩, congrArg Prod.snd he⟩
    rwa [mul_inv_cancel_left]
  refine ⟨f,⟨?_,?_,?_⟩,fi⟩
  · intro x _ y _ z _ he
    exact mul_left_cancel (show x⁻¹ * y = x⁻¹ * z from congrArg Prod.fst he)
  · rintro ⟨g,i⟩
    let T := A.filter fun x => (g,i) ∈ A.image (f x)
    have ht (x : G) (hx : x ∈ T) : x ∈ rows g ∧ rank g x / b = i :=
      fp g i x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    have hc : T.card ≤ (range b).card := by
      apply card_le_card_of_injOn (fun x => rank g x % b)
      · exact fun x _ => mem_range.mpr (Nat.mod_lt _ hb)
      · intro x hx y hy he
        apply hinj g (ht x hx).1 (ht y hy).1
        have h₁ := Nat.mod_add_div (rank g x) b
        have h₂ := Nat.mod_add_div (rank g y) b
        change rank g x % b = rank g y % b at he
        rw [(ht x hx).2,he] at h₁
        rw [(ht y hy).2] at h₂
        exact h₁.symm.trans h₂
    rw [card_range] at hc
    exact (Nat.mul_le_mul_left k hc).trans (Nat.mul_div_le _ _)
  · let parts (g : G) := (range ((rows g).card / b + 1)).image (fun i => (g,i))
    have hs : palette f A A ⊆ (diff A).biUnion parts := by
      rintro ⟨g,i⟩ hg
      obtain ⟨x,hx,y,hy,he⟩ := mem_palette.mp hg
      have hdg : g ∈ diff A := (show x⁻¹*y = g from congrArg Prod.fst he) ▸
        (mem_diff_of_mem hx hy)
      obtain ⟨hr,hi⟩ := fp g i x hx (mem_image.mpr ⟨y,hy,he⟩)
      refine mem_biUnion.mpr ⟨g,hdg,mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩⟩
      rw [← hi]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (hlt g x hr).le)
    have hsum : (∑ g ∈ diff A, (rows g).card) ≤ A.card * A.card := by
      unfold rows
      simp only [card_filter]
      rw [sum_comm]
      rw [← sum_const_nat (s := A) (f := fun _ => A.card) (fun _ _ => rfl)]
      apply sum_le_sum
      intro x hx
      rw [← card_filter]
      exact card_le_card_of_injOn (fun g => x * g)
        (fun _ h => (mem_filter.mp h).2) (fun _ _ _ _ h => mul_left_cancel h)
    have hb' : A.card ≤ 2 * b * k := by
      have hmod := Nat.mod_lt A.card hk
      have he : A.card % k + k * b = A.card := Nat.mod_add_div _ _
      have hle : k ≤ k*b := by simpa using Nat.mul_le_mul_left k hb
      rw [Nat.mul_assoc, Nat.mul_comm b k]
      omega
    have full : (∑ g ∈ diff A, (rows g).card / b) ≤ 2*k*A.card := by
      apply Nat.le_of_mul_le_mul_left _ hb
      rw [mul_sum]
      calc
        _ ≤ ∑ g ∈ diff A, (rows g).card := sum_le_sum fun _ _ => Nat.mul_div_le _ _
        _ ≤ A.card * A.card := hsum
        _ ≤ 2*b*k*A.card := Nat.mul_le_mul_right _ hb'
        _ = _ := by rw [← mul_assoc, ← mul_assoc, mul_comm b 2]
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ g ∈ diff A, ((rows g).card / b + 1) :=
        sum_le_sum fun g _ => card_image_le.trans (card_range _).le
      _ ≤ 3*k*A.card := by
        rw [sum_add_distrib, sum_const_nat (f := fun _ => (1:ℕ)) (fun _ _ => rfl), mul_one]
        rw [Nat.mul_assoc] at full
        rw [Nat.mul_assoc]
        omega

end Ramsey.Proper
