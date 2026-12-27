module
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

/-! Discrete scales for a bounded number of descents through derived subgroups. -/

@[expose] public noncomputable section
namespace BGT.Gap
set_option exponentiation.threshold 1100

/-- An upper bound for the number of strict doublings in an ambient ball. -/
def cutoff (u : ℕ) := u^500*u + 1

/-- Cost of generating one derived subgroup. -/
def expense (u : ℕ) := 2*cutoff u + 4

def initial (u : ℕ) := 2 * 2^(u^50)

/-- A bound for the word length of all generators during one descent. -/
def cost (u : ℕ) := 2^(u^60)

structure Scale (u L : ℕ) : Prop where
  big : 1048576 ≤ u
  dominates : u^1000 ≤ 2^u
  exp : L = 2^(u^500)

namespace Scale
variable {u L : ℕ} (h : Scale u L)
include h

theorem up : 0 < u := by have := h.big; omega

theorem lp : 0 < L := by rw [h.exp]; positivity

theorem ul : u ≤ L := by
  rw [h.exp]
  exact ((Nat.le_self_pow (by decide : 500 ≠ 0) u).trans (Nat.lt_two_pow_self (n := u^500)).le)

theorem large : 1048576 ≤ L := h.big.trans h.ul

theorem vol_cut : L^u < 2^(cutoff u) := by
  rw [h.exp,← pow_mul,cutoff]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem expense_le : expense u ≤ 2^u := by
  have b := h.big
  have z : 1 ≤ u^501 := Nat.one_le_pow _ _ h.up
  calc
    expense u = 2*u^501+6 := by unfold expense cutoff; ring
    _ ≤ u^501*u := (show 2*u^501+6 ≤ u^501*8 by omega).trans
      (Nat.mul_le_mul_left _ (by omega))
    _ = u^502 := (pow_succ _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right h.up (by decide : 502 ≤ 1000)).trans h.dominates

theorem cutoff_le : cutoff u ≤ L := by
  have e : cutoff u ≤ expense u := by unfold expense; omega
  rw [h.exp]
  exact (e.trans h.expense_le).trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))

theorem trim_le : 2*cutoff u+1 ≤ L := by
  rw [h.exp]
  exact (show 2*cutoff u+1 ≤ expense u by unfold expense; omega).trans
    (h.expense_le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)))

theorem stage_le : expense u * cutoff u ≤ L := by
  have e : cutoff u ≤ expense u := by unfold expense; omega
  have two : u+u ≤ u^500 := by
    have := h.big
    exact (by nlinarith : u+u ≤ u^2).trans (Nat.pow_le_pow_right h.up (by decide))
  rw [h.exp]
  exact (Nat.mul_le_mul h.expense_le (e.trans h.expense_le)).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) two)

theorem levels_le : initial u * (expense u)^(u+1) ≤ cost u := by
  have b := h.big
  have a : u^50 ≤ u^59 := Nat.pow_le_pow_right h.up (by decide)
  have f : u*u ≤ u^59 := by rw [← sq]; exact Nat.pow_le_pow_right h.up (by decide)
  have p : u ≤ u^59 := Nat.le_self_pow (by decide) _
  have g : 1+u^50+u*(u+1) ≤ u^60 := by
    rw [pow_succ u 59]
    have t : u^59 * 4 ≤ u^59 * u := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add,mul_one]
    omega
  calc
    _ ≤ initial u * (2^u)^(u+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.expense_le _)
    _ = 2^(1+u^50+u*(u+1)) := by rw [initial,← pow_mul,pow_add,pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) g

theorem total : (2 * cost u)^(u+1) ≤ L := by
  have b := h.big
  have ep : 1 ≤ u^60 := Nat.one_le_pow _ _ h.up
  have t : (1+u^60)*(u+1) ≤ u^500 := by
    calc
      _ ≤ (2*u^60)*(2*u) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4*u^61 := by ring
      _ ≤ u*u^61 := Nat.mul_le_mul_right _ (by omega)
      _ = u^62 := (pow_succ' _ 61).symm
      _ ≤ _ := Nat.pow_le_pow_right h.up (by decide)
  rw [cost,h.exp,show 2*2^(u^60) = 2^(1+u^60) by rw [pow_add,pow_one],← pow_mul]
  exact Nat.pow_le_pow_right (by decide) t

theorem cost_le : cost u ≤ L := by
  rw [cost,h.exp]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right h.up (by decide))

theorem palette : 2^(u^50) ≤ L := by
  rw [h.exp]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right h.up (by decide))

theorem iterations : L^150 ≤ 2^(2^u) := by
  have := h.big
  have t : u^500 * 150 ≤ 2^u := by
    calc
      _ ≤ u^500*u := Nat.mul_le_mul_left _ (by omega)
      _ = u^501 := (pow_succ _ _).symm
      _ ≤ _ := (Nat.pow_le_pow_right h.up (by decide : 501 ≤ 1000)).trans h.dominates
  rw [h.exp,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) t

end Scale
end BGT.Gap
