import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Statement for separate review

This file imports only Mathlib. A sample is a Boolean function on the
nonidentity permutations, subject solely to inversion symmetry. The random
inequality counts bad samples and all samples, clearing the denominator.
The natural number operation Nat.log 2 is the floor of the base-two log.
-/
set_option autoImplicit false

def SymmetricRamseyTarget : Prop :=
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
        A.card ≤ C * Nat.log 2 n.factorial)
