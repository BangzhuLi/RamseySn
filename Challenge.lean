module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite

public section

/-!
# Ramsey Cayley graphs on symmetric groups, Theorem 1.1

A sample assigns a Boolean colour to every nonidentity permutation, with equal
colours on inverses. The uniform law on these functions gives one independent
fair bit per inversion orbit, including one bit for each involution.
A monochromatic set of vertices is a clique or an independent set.
-/

set_option autoImplicit false

/-- For any sufficiently large fixed C and all sufficiently large n depending
on C, the probability of a monochromatic set of size at least m is bounded by
4(m+3) / 2^⌊m/8⌋. Here m = C ⌊log₂(n!)⌋. The second conjunct gives a single
constant working for every n ≥ 2 in the existence statement. -/
theorem Ramsey.alon_symmetric :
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
  sorry
