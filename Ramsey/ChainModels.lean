module

public import Ramsey.Chain
public import Ramsey.IndexCodes

@[expose] public section

/-!
# Two rounds of finite group-type coding

Models are picked from the original family of permutation subgroups.
For groups whose order reaches the threshold, encode a small subgroup's
table, then use its one-generator extension of index at most n and a
final extension of index at most B/t. The arithmetic treats B < t separately.
-/

namespace Ramsey.Model

open Finset Subgroup
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Abstract finite-record transfer along one subgroup inclusion. -/
def LiftModels : Prop :=
  ∀ {I : Type} (F : I → Type) [∀ i, Group (F i)] [∀ i, Fintype (F i)]
    (H : ∀ i, Subgroup (F i)) [∀ i, Fintype (H i)] (P : Finset I) (t r a b : ℕ),
    0 < t → 0 < r → t ≤ 2^a →
    (∀ i, Nat.card (H i) ≤ t) →
    (∀ i, (H i).index ≤ r) →
    (∀ i, ∃ g : Fin b → F i,
      Subgroup.closure (Set.range (H i).subtype ∪ Set.range g) = ⊤) →
    (∀ i, Represents (fun j => ↥(H j)) P i) →
      ∃ Q : Finset I, Q.card ≤ P.card * liftCost t r a b ∧ ∀ i, Represents F Q i

private theorem across_threshold (lifts : LiftModels) (n B t a d : ℕ)
    (hn : 0 < n) (ht : 2 ≤ t) (ha : B ≤ 2^a) (hd : t ≤ 2^d) (htB : t ≤ B)
    {I : Type} (F : I → Subgroup (Equiv.Perm (Fin n)))
    (lo : ∀ i, t ≤ Nat.card (F i)) (hi : ∀ i, Nat.card (F i) ≤ B) :
    ∃ P : Finset I,
      P.card ≤ (baseCost t * liftCost t n d 1) * liftCost B (B/t) a a ∧
      ∀ i, Represents (fun j => ↥(F j)) P i := by
  classical
  have h (i : I) := Ramsey.Model.split (F i) ht ha (hi i) (lo i)
  choose H K info using h
  have gen (i : I) : ∃ g : Fin a → F i,
      Subgroup.closure (Set.range (H i).subtype ∪ Set.range g) = ⊤ := by
    obtain ⟨g,hg⟩ := (info i).2.2.2.2.2.2
    exact ⟨g, top_unique (hg ▸
      Subgroup.closure_mono (Set.subset_union_right (s := Set.range (H i).subtype)
        (t := Set.range g)))⟩
  have ht0 : 0 < t := by omega
  have hr : 0 < B/t := Nat.div_pos htB ht0
  obtain ⟨P,hP,eP⟩ := base_models (fun j => ↥(K j)) t ht0
    (fun i => (info i).2.2.2.1)
  obtain ⟨Q,hQ,eQ⟩ := lifts (fun j => ↥(H j)) K P t n d 1 ht0 hn hd
    (fun i => (info i).2.2.2.1)
    (fun i => (info i).2.2.2.2.1)
    (fun i => (info i).2.2.2.2.2.1) eP
  obtain ⟨R,hR,eR⟩ := lifts (fun j => ↥(F j)) H Q B (B/t) a a (by omega) hr ha
    (fun i => (info i).1)
    (fun i => (info i).2.2.1) gen eQ
  exact ⟨R,hR.trans (Nat.mul_le_mul_right _ (hQ.trans (Nat.mul_le_mul_right _ hP))),eR⟩

private theorem small_pool (n B t : ℕ) (ht : 2 ≤ t) :
    ∃ P : Finset (Subgroup (Equiv.Perm (Fin n))), P.card ≤ baseCost t ∧
      (∀ H ∈ P, Nat.card H ≤ B) ∧
      ∀ H : Subgroup (Equiv.Perm (Fin n)), Nat.card H ≤ B → Nat.card H < t →
        ∃ K ∈ P, Nonempty (K ≃* H) := by
  classical
  let I := {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H ≤ B ∧ Nat.card H < t}
  obtain ⟨S,hS,eS⟩ := base_models (fun i : I => ↥i.val) t (by omega)
    (fun i => i.property.2.le)
  refine ⟨S.image Subtype.val, card_image_le.trans hS, ?_, ?_⟩
  · intro H hH
    obtain ⟨i,_,rfl⟩ := mem_image.mp hH
    exact i.property.1
  · intro H hi hlo
    obtain ⟨i,hs,e⟩ := eS ⟨H,hi,hlo⟩
    exact ⟨i.val,mem_image_of_mem _ hs,e⟩

private theorem large_pool (lifts : LiftModels) (n B t a d : ℕ)
    (hn : 0 < n) (ht : 2 ≤ t) (ha : B ≤ 2^a) (hd : t ≤ 2^d) :
    ∃ P : Finset (Subgroup (Equiv.Perm (Fin n))),
      P.card ≤ (baseCost t * liftCost t n d 1) * liftCost B (B/t) a a ∧
      (∀ H ∈ P, Nat.card H ≤ B) ∧
      ∀ H : Subgroup (Equiv.Perm (Fin n)), Nat.card H ≤ B → t ≤ Nat.card H →
        ∃ K ∈ P, Nonempty (K ≃* H) := by
  classical
  by_cases htB : t ≤ B
  · let I := {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H ≤ B ∧ t ≤ Nat.card H}
    obtain ⟨S,hS,eS⟩ := across_threshold lifts n B t a d hn ht ha hd htB
      (fun i : I => i.val) (fun i => i.property.2) (fun i => i.property.1)
    refine ⟨S.image Subtype.val, card_image_le.trans hS, ?_, ?_⟩
    · intro H hH
      obtain ⟨i,_,rfl⟩ := mem_image.mp hH
      exact i.property.1
    · intro H hi hlo
      obtain ⟨i,hs,e⟩ := eS ⟨H,hi,hlo⟩
      exact ⟨i.val,mem_image_of_mem _ hs,e⟩
  · exact ⟨∅,by simp,by simp,fun _ hi hlo => (htB (hlo.trans hi)).elim⟩

/-- A pool containing at least one model of each permutation subgroup type
of order at most B. The only additional input is the general index lift. -/
theorem pool_of_lifts (lifts : LiftModels) (n B t a d : ℕ)
    (hn : 0 < n) (ht : 2 ≤ t) (ha : B ≤ 2^a) (hd : t ≤ 2^d) :
    ∃ pool : Finset (Subgroup (Equiv.Perm (Fin n))),
      pool.card ≤ allCost n B t a d ∧
      (∀ H ∈ pool, Nat.card H ≤ B) ∧
      ∀ H : Subgroup (Equiv.Perm (Fin n)), Nat.card H ≤ B →
        ∃ K ∈ pool, Nonempty (K ≃* H) := by
  classical
  obtain ⟨P,hP,sP,eP⟩ := small_pool n B t ht
  obtain ⟨Q,hQ,sQ,eQ⟩ := large_pool lifts n B t a d hn ht ha hd
  refine ⟨P ∪ Q, (card_union_le _ _).trans (Nat.add_le_add hP hQ), ?_, ?_⟩
  · intro H hH
    exact (mem_union.mp hH).elim (sP H) (sQ H)
  · intro H hH
    rcases lt_or_ge (Nat.card H) t with l | r
    · obtain ⟨K,hk,he⟩ := eP H hH l
      exact ⟨K,mem_union_left _ hk,he⟩
    · obtain ⟨K,hk,he⟩ := eQ H hH r
      exact ⟨K,mem_union_right _ hk,he⟩

end
end Ramsey.Model
