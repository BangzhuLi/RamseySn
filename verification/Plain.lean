import Ramsey

/-!
# Independent statement check

Here a uniformly random outcome is an actual inversion-invariant Boolean
function on the nonidentity elements. The number of bad functions is
compared to the number of all such functions. No extra bit is sampled.
-/

namespace Ramsey.Plain
open Ramsey.Precise Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Invariant (G : Type) [Group G] :=
  {f : {g : G // g ≠ 1} → Bool //
    ∀ g, f g = f ⟨g.val⁻¹, inv_ne_one.mpr g.property⟩}

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

private def representative (i : Orbit G) : Nonidentity G :=
  Classical.choose (orbit_surjective i)

private theorem rep_spec (i : Orbit G) : orbit (representative i) = i :=
  Classical.choose_spec (orbit_surjective i)

/-- Invariant functions and independent assignments to orbits correspond
bijectively, including fixed points of inversion. -/
def colourEquiv (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    (Orbit G → Bool) ≃ Invariant G where
  toFun c := ⟨colour c, symmetric c⟩
  invFun f i := f.val (representative i)
  left_inv c := by
    funext i
    exact congrArg c (rep_spec i)
  right_inv f := by
    apply Subtype.ext
    funext g
    change f.val (representative (orbit g)) = f.val g
    rcases (orbit_eq _ _).mp (rep_spec (orbit g)) with he | he
    · exact congrArg f.val (Subtype.ext he)
    · exact (congrArg f.val (show representative (orbit g) = inverse g from
        Subtype.ext he)).trans (f.property g).symm

def badFunctions (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    Finset (Invariant G) :=
  univ.filter fun f => ∃ A : Finset G, m ≤ A.card ∧
    ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, ∀ h : x ≠ y,
      f.val ⟨x⁻¹ * y, fun e => h (inv_mul_eq_one.mp e)⟩ = b

theorem badFunctions_card (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    (badFunctions G m).card = (failures G m).card := by
  have hm (c : Orbit G → Bool) : colourEquiv G c ∈ badFunctions G m ↔ c ∈ failures G m := by
    rw [failure_iff, badFunctions, mem_filter, and_iff_right (mem_univ _)]
    rfl
  have he : badFunctions G m = (failures G m).map (colourEquiv G).toEmbedding := by
    ext f
    obtain ⟨c,rfl⟩ := (colourEquiv G).surjective f
    exact (hm c).trans (mem_map' (colourEquiv G).toEmbedding).symm
  rw [he, card_map]

theorem allFunctions_card (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    Fintype.card (Invariant G) = 2 ^ Fintype.card (Orbit G) :=
  (Fintype.card_congr (colourEquiv G)).symm.trans (Transfer.card_bool_colorings _)

private theorem proportion (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (m : ℕ) (h : (failures G m).card * 2^(m/8) ≤ 4*(m+3)*2^Fintype.card (Orbit G)) :
    Nat.card {f : Invariant G // ∃ A : Finset G, m ≤ A.card ∧
      ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, ∀ h : x ≠ y,
        f.val ⟨x⁻¹*y,fun e => h (inv_mul_eq_one.mp e)⟩ = b} * 2^(m/8) ≤
      4*(m+3)*Nat.card (Invariant G) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (badFunctions G m).card * 2^(m/8) ≤ 4*(m+3)*Fintype.card (Invariant G)
  rw [badFunctions_card, allFunctions_card]
  exact h

/-- This public type expands the group, the colourings, the event, and
the two estimates. Its input is precisely the pair of project conclusions. -/
theorem plain (h : RandomBound ∧ NonidentityGraphBound) :
    (∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let m := C * Nat.log 2 n.factorial
      let Ω := {f : {g : Equiv.Perm (Fin n) // g ≠ 1} → Bool //
        ∀ g, f g = f ⟨g.val⁻¹, inv_ne_one.mpr g.property⟩}
      Nat.card {f : Ω // ∃ A : Finset (Equiv.Perm (Fin n)), m ≤ A.card ∧
        ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, ∀ hxy : x ≠ y,
          f.val ⟨x⁻¹ * y, fun e => hxy (inv_mul_eq_one.mp e)⟩ = b} *
        2^(m/8) ≤ 4*(m+3)*Nat.card Ω) ∧
    (∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ f : {g : Equiv.Perm (Fin n) // g ≠ 1} → Bool,
        (∀ g, f g = f ⟨g.val⁻¹, inv_ne_one.mpr g.property⟩) ∧
        ∀ A : Finset (Equiv.Perm (Fin n)),
          (∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, ∀ hxy : x ≠ y,
            f ⟨x⁻¹ * y, fun e => hxy (inv_mul_eq_one.mp e)⟩ = b) →
          A.card ≤ C * Nat.log 2 n.factorial) := by
  refine ⟨?_,h.2⟩
  obtain ⟨C₀,h₀,hp⟩ := h.1
  refine ⟨C₀,h₀,fun C hC => ?_⟩
  obtain ⟨N, hN⟩ := hp C hC
  refine ⟨N,fun n hn => ?_⟩
  let m := C * Nat.log 2 n.factorial
  exact proportion (Equiv.Perm (Fin n)) m (hN n hn)

end
end Ramsey.Plain

#print axioms Ramsey.Plain.colourEquiv
#print axioms Ramsey.Plain.badFunctions_card
#print axioms Ramsey.Plain.plain
#check Ramsey.Plain.plain
