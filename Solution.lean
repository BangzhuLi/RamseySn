module

public import ApplyGupta
public import Plain

public section

set_option autoImplicit false

/-- Theorem 1.1 with the structure theorem supplied by EffectiveBGT. -/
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
  exact Ramsey.Plain.plain (Ramsey.main Ramsey.Gupta.linked_global_word_box)
