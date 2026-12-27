module
public import EffectiveBGT.Statement
public import Mathlib.Data.Nat.Log

/-! Quasipolynomial size bounds with polylogarithmic rank and step for
the 200-local form of Theorem 1.1. -/

@[expose] public section
namespace BGT

def Theorem11Quasipoly : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2^32) (Nat.clog 2 k)
    ∀ (G : Type) (L : Local G) (A : Finset G), L.Approximate K A →
      ∃ (P : Finset G) (r s : ℕ) (C : ℝ),
        P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
        A.card ≤ 2^(u^23120000)*P.card ∧
        (∃ X ⊆ A, X.card ≤ 2^(u^23120000) ∧ (A : Set G) ⊆ L.pair X P) ∧
        r ≤ u^11560000 ∧ s ≤ u^11560000 ∧ C ≤ (2:ℝ)^(u^11560000) ∧
        CosetNormal L P r s C

end BGT
