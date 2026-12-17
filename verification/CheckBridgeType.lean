import Ramsey.GuptaBridge
open scoped Pointwise
open Classical
namespace IndependentAudit
open Subgroup
def Fits {r : ℕ} (N : Fin r → ℝ) (w : List (Fin r × Bool)) : Prop :=
  ∀ i, ((w.filter (fun a => a.1 == i)).length : ℝ) ≤ N i

def wordValue {G : Type} [Group G] {r : ℕ}
    (v : Fin r → G) (w : List (Fin r × Bool)) : G :=
  (w.map fun a => if a.2 then v a.1 else (v a.1)⁻¹).prod


def ExternalType : Prop := ∀ {G : Type} [Group G] [DecidableEq G]
    (A : Finset G) (K : ℝ) (_hk : 1 ≤ K)
    (_one : (1:G) ∈ A) (_inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (_cover : ∃ X : Finset G, (1:G) ∈ X ∧ (∀ a ∈ X, a⁻¹ ∈ X) ∧
      X ⊆ A^3 ∧ (X.card : ℝ) ≤ K ∧ A^2 ⊆ X*A),
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2^32) (Nat.clog 2 k)
    ∃ (P X : Finset G) (r : ℕ) (H : Subgroup G)
      (v : Fin r → G) (N : Fin r → ℝ),
      P.Nonempty ∧ P ⊆ A^4 ∧ X ⊆ A ∧ A ⊆ X*P ∧
      X.card ≤ 2^(u^23120000) ∧ r ≤ u^11560000 ∧
      Finite H ∧ (H : Set G) ⊆ P ∧
      (∀ i, 0 < N i) ∧ (∀ i, v i ∈ Subgroup.normalizer H) ∧
      ∀ x : G, x ∈ P ↔ ∃ w : List (Fin r × Bool),
        Fits N w ∧ ∃ h ∈ H, wordValue v w * h = x
end IndependentAudit

example : Ramsey.Gupta.GlobalWordBox = IndependentAudit.ExternalType := rfl
example (h : IndependentAudit.ExternalType) : Ramsey.Scales.GuptaInput :=
  Ramsey.Gupta.gupta_input h
#print axioms Ramsey.Gupta.gupta_input
