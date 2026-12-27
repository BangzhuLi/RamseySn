module

public import Ramsey.ScalesExternal
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# The exact global real-parameter input and its integer specialisation

The proposition GlobalWordBox has the type of the theorem
IndependentAudit.global_word_box_quasipoly in external/IndependentBridge.lean.
Use the full real bound, not a restriction to natural radii. The rank and
covering exponents are those of the upstream theorem. All conversions to
the project's finite-set operations and word budgets are proved here.
-/

namespace Ramsey.Gupta
open Ramsey.Growth Ramsey.Words Ramsey.Scales Ramsey.Transfer
open scoped Pointwise

/-- Count occurrences of either sign, as in the global word-box statement. -/
def Fits {r : ℕ} (N : Fin r → ℝ) (w : List (Fin r × Bool)) : Prop :=
  ∀ i, ((w.filter (fun a => a.1 == i)).length : ℝ) ≤ N i

def wordValue {G : Type} [Group G] {r : ℕ}
    (v : Fin r → G) (w : List (Fin r × Bool)) : G :=
  (w.map fun a => if a.2 then v a.1 else (v a.1)⁻¹).prod

/-- This declaration is a proposition. No proof of the external theorem
is silently introduced into the main project. -/
def GlobalWordBox : Prop :=
  ∀ {G : Type} [Group G] [DecidableEq G]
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

variable {G : Type} [Group G] [DecidableEq G]

theorem times_eq (A B : Finset G) : times A B = A * B := by
  ext x
  rw [mem_times,Finset.mem_mul]

theorem power_eq (A : Finset G) (n : ℕ) : power A n = A ^ n := by
  induction n with
  | zero => rw [power,pow_zero]; rfl
  | succ n ih => rw [power,times_eq,ih,pow_succ']

theorem cover_real {A : Finset G} {k : ℕ} (h : IsApproximateGroup A k) :
    ∃ X : Finset G, (1:G) ∈ X ∧ (∀ a ∈ X, a⁻¹ ∈ X) ∧
      X ⊆ A^3 ∧ (X.card : ℝ) ≤ (k : ℝ) ∧ A^2 ⊆ X*A := by
  obtain ⟨X,hx,ho,hi,hk,hc⟩ := h.cover
  refine ⟨X,ho,hi,by rwa [← power_eq],by exact_mod_cast hk,?_⟩
  rw [pow_two,← times_eq,← times_eq]
  exact hc

omit [DecidableEq G] in
theorem isBox_of_real {r : ℕ} {P : Finset G} {H : Subgroup G}
    {v : Fin r → G} {N : Fin r → ℝ}
    (hpos : ∀ i, 0 < N i) (hnorm : ∀ i, v i ∈ Subgroup.normalizer H)
    (hbox : ∀ x : G, x ∈ P ↔ ∃ w : List (Fin r × Bool),
        Fits N w ∧ ∃ h ∈ H, wordValue v w * h = x) :
    IsBox P H v (fun i a => (a : ℝ) ≤ N i) where
  zero i := by rw [Nat.cast_zero]; exact (hpos i).le
  lower i a b h ha := (Nat.cast_le.mpr h).trans ha
  normalizes := hnorm
  mem := hbox

theorem structure_of_global (h : GlobalWordBox) (K : ℕ) (hk : 1 ≤ K) :
    StructureInput G K (guptaU K ^ 11560000) (2^(guptaU K ^ 23120000)) := by
  intro R hr
  have cover := h R K (by exact_mod_cast hk) hr.one_mem hr.inv_mem (cover_real hr)
  have hc : guptaU ⌈(K : ℝ)⌉₊ = guptaU K := congrArg guptaU (Nat.ceil_natCast K)
  obtain ⟨P,X,r,H,v,N,_,hp,_,hcov,hx,hrk,_,_,hpos,hnorm,hbox⟩ := cover
  rw [← power_eq] at hp
  rw [← times_eq] at hcov
  have hsize := hx.trans_eq (congrArg (fun t : ℕ => (2 : ℕ)^(t^23120000)) hc)
  have hrank := hrk.trans_eq (congrArg (fun t : ℕ => t^11560000) hc)
  exact ⟨P,X,hp,hcov,hsize,r,hrank,H,v,_,isBox_of_real hpos hnorm hbox⟩

/-- The external statement implies the precise fixed numerical input required
by the symmetric group argument. -/
theorem gupta_input (h : GlobalWordBox) : GuptaInput :=
  fun _ K hk => structure_of_global h K hk

end Ramsey.Gupta
