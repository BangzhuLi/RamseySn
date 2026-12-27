module

public import Ramsey.Transfer

@[expose] public section

/-!
# The large-component hypothesis

A connected part of at least one quarter of a finite set of group elements,
using a small list of directed difference labels. Paths may traverse edges
in either direction and visit other vertices of the set.
-/

namespace Ramsey.Tree

open Finset Ramsey.Transfer
set_option autoImplicit false

variable {G : Type} [Group G] [DecidableEq G]

/-- A quarter of A is connected inside A using at most u labels. -/
def Large (A : Finset G) (u : ℕ) : Prop :=
  ∃ B S : Finset G, B ⊆ A ∧ A.card ≤ 4 * B.card ∧ S ⊆ diff A ∧ S.card ≤ u ∧
    ∀ x ∈ B, ∀ y ∈ B, Relation.EqvGen
      (fun a b => a ∈ A ∧ b ∈ A ∧ a⁻¹ * b ∈ S) x y

end Ramsey.Tree
