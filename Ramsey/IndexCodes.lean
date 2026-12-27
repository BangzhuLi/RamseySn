module

public import Ramsey.Index
public import Ramsey.CodeBudget

@[expose] public section

/-!
# Finite codebooks for group isomorphism types

The indexing family may contain many copies of the same abstract group.
Selecting one representative for each realised code suffices.
-/

namespace Ramsey.Model

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {I : Type} (F : I → Type) [∀ i, Group (F i)]

def Represents (P : Finset I) (i : I) : Prop :=
  ∃ j ∈ P, Nonempty (F j ≃* F i)

/-- Pick an actual model for each valid code. -/
theorem selectCodes {C : Type} [Finite C] (valid : I → C → Prop)
    (unique : ∀ i j c, valid i c → valid j c → Nonempty (F i ≃* F j)) :
    ∃ P : Finset I, P.card ≤ Nat.card C ∧
      ∀ i c, valid i c → Represents F P i := by
  classical
  let := Fintype.ofFinite C
  let S := (univ : Finset C).filter fun c => ∃ i, valid i c
  have hp (c : ↥S) : ∃ i, valid i c.val := (mem_filter.mp c.property).2
  choose f hf using hp
  refine ⟨univ.image f, card_image_le.trans ?_, ?_⟩
  · rw [card_univ, Fintype.card_coe, Nat.card_eq_fintype_card]
    exact card_le_univ S
  · intro i c h
    let x : ↥S := ⟨c, mem_filter.mpr ⟨mem_univ _,i,h⟩⟩
    exact ⟨f x,mem_image_of_mem _ (mem_univ x),unique _ _ _ (hf x) h⟩

/-- Take the union of finite model pools over any index set. -/
theorem combineCodes {J : Type} (S : Finset J) (cost : ℕ) (valid : J → I → Prop)
    (pools : ∀ x ∈ S, ∃ P : Finset I, P.card ≤ cost ∧
      ∀ i, valid x i → Represents F P i) :
    ∃ P : Finset I, P.card ≤ S.card * cost ∧
      ∀ i, (∃ x ∈ S, valid x i) → Represents F P i := by
  classical
  have h (x : ↥S) := pools x.val x.property
  choose Q hq he using h
  refine ⟨univ.biUnion Q, card_biUnion_le.trans ?_, ?_⟩
  · have hsum := sum_le_sum (s := univ) (fun x _ => hq x)
    simpa using hsum
  · rintro i ⟨x,hx,hi⟩
    obtain ⟨j,hj,e⟩ := he ⟨x,hx⟩ i hi
    exact ⟨j,mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,hj⟩,e⟩

def Multiplication (h : ℕ) (i : I) (c : Fin h → Fin h → Fin h) : Prop :=
  ∃ e : F i ≃ Fin h, ∀ x y, e (x*y) = c (e x) (e y)

private theorem mult_unique (h : ℕ) (i j : I) (c : Fin h → Fin h → Fin h)
    (hi : Multiplication F h i c) (hj : Multiplication F h j c) :
    Nonempty (F i ≃* F j) := by
  obtain ⟨e,he⟩ := hi
  obtain ⟨e',he'⟩ := hj
  refine ⟨{ toEquiv := e.trans e'.symm, map_mul' := ?_ }⟩
  intro x y
  apply e'.injective
  change e' (e'.symm (e (x*y))) = e' (e'.symm (e x) * e'.symm (e y))
  rw [e'.apply_symm_apply, he, he', e'.apply_symm_apply, e'.apply_symm_apply]

theorem base_models [∀ i, Fintype (F i)] (t : ℕ) (ht : 0 < t)
    (size : ∀ i, Nat.card (F i) ≤ t) :
    ∃ P : Finset I, P.card ≤ baseCost t ∧ ∀ i, Represents F P i := by
  classical
  have hpool (h : ℕ) (hh : h ∈ range (t+1)) :
      ∃ P : Finset I, P.card ≤ t^(t*t) ∧
        ∀ i, Nat.card (F i) = h → Represents F P i := by
    have hlo : h ≤ t := Nat.le_of_lt_succ (mem_range.mp hh)
    obtain ⟨P,hp,hv⟩ := selectCodes F (Multiplication F h) (mult_unique F h)
    refine ⟨P,hp.trans ?_, ?_⟩
    · rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin,
        ← pow_mul]
      exact (Nat.pow_le_pow_left hlo _).trans
        (Nat.pow_le_pow_right ht (Nat.mul_le_mul hlo hlo))
    · intro i he
      rw [Nat.card_eq_fintype_card] at he
      let e := Fintype.equivFinOfCardEq he
      exact hv i (fun x y => e (e.symm x * e.symm y)) ⟨e,fun x y => by simp⟩
  obtain ⟨P,hp,hv⟩ := combineCodes F (range (t+1)) (t^(t*t))
    (fun h i => Nat.card (F i) = h) hpool
  rw [card_range] at hp
  exact ⟨P,hp,fun i => hv i ⟨_, mem_range.mpr (Nat.lt_succ_of_le (size i)),rfl⟩⟩

end
end Ramsey.Model
