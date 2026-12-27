module

public import Ramsey.ProperMerge
public import Ramsey.ProperRefine
public import Ramsey.TreeBase

@[expose] public section

/-!
# Sparse difference labels connecting a quarter of a target

Combine coloured exploration and deterministic merging. No group
structure beyond the group operations on A is required.
-/
namespace Ramsey.Proper
open Finset Ramsey.Transfer
variable {G : Type} [Group G] [DecidableEq G]

private theorem budget (k l : ℕ) :
    400*k + 1536*(l+1) ≤ 10000*(k+l+1) := by
  rw [Nat.add_assoc k l 1,Nat.mul_add 10000]
  exact Nat.add_le_add (Nat.mul_le_mul_right k (by decide : 400 ≤ 10000))
    (Nat.mul_le_mul_right (l+1) (by decide : 1536 ≤ 10000))

theorem large (A : Finset G) (k : ℕ) (hm : 64 ≤ A.card) (hk : 1 ≤ k)
    (hd : (diff A).card ≤ k*A.card) :
    Ramsey.Tree.Large A (10000*(k+Nat.log 2 A.card+1)) := by
  by_cases hka : k ≤ A.card
  · obtain ⟨f,h,he⟩ := refine_diff A k hk hka hd
    obtain ⟨B,T,hb,hbc,ht,htc,hrel⟩ := giant h hm hk
    refine ⟨B,T.image Prod.fst,hb,hbc,?_,card_image_le.trans
      (htc.trans (budget _ _)),?_⟩
    · intro g hg
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_palette.mp (ht ha)
      rw [he]
      exact mem_diff_of_mem hx hy
    · intro x hx y hy
      refine Relation.EqvGen.mono ?_ _ _ (hrel x hx y hy)
      intro a b hed
      exact ⟨hed.1,hed.2.1,mem_image.mpr ⟨f a b,hed.2.2,he _ _⟩⟩
  · obtain ⟨r,hr⟩ := card_pos.mp (show 0 < A.card by omega)
    let S := A.image fun a => r⁻¹ * a
    refine ⟨A,S,Subset.rfl,by omega,?_,?_,?_⟩
    · intro g hg
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
      exact mem_diff_of_mem hr ha
    · exact card_image_le.trans ((le_of_not_ge hka).trans ((Nat.le_add_right _ _).trans
        ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))))
    · intro a ha b hb
      exact .trans _ r _ (.symm _ _ (.rel _ _ ⟨hr,ha,mem_image_of_mem _ ha⟩))
        (.rel _ _ ⟨hr,hb,mem_image_of_mem _ hb⟩)

end Ramsey.Proper
