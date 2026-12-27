module
public import EffectiveBGT.RelativeBottom
public import EffectiveBGT.GapReal

/-! A common scale for all the active subgroups. The digit size is D.
The ambient test radius and the working range are larger powers of D. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Classical
open scoped Pointwise

set_option exponentiation.threshold 100000

def bits (u : ℕ) := u^19990
def outer (u D : ℕ) := D^(u^10)
def reach (u D : ℕ) := D^(u^9)
def growth (u : ℕ) := 2^(u^4)
def mesh (u : ℕ) := 2^(u^13)
def stop (u : ℕ) := 2^(u^16)
def height (u : ℕ) := 2^(u^18)
def shifts (u : ℕ) := u^3 * bits u + 1
def span (u : ℕ) := shifts u * (4*200)

structure Frame (u D : ℕ) : Prop where
  big : 4294967296 ≤ u
  exp : D = 2^(bits u)

variable {u D L : ℕ}

namespace Frame
variable (h : Frame u D)
include h

theorem up : 0 < u := by have := h.big; omega
theorem two : 2 ≤ u := by have := h.big; omega
theorem u_pow {a : ℕ} (p : 0 < a) : u ≤ u^a := (pow_one u).symm.le.trans (Nat.pow_le_pow_right h.up p)
theorem add_pow (a : ℕ) : u^a+u^a ≤ u^(a+1) := by
  rw [← two_mul,pow_succ']
  exact Nat.mul_le_mul_right _ h.two

theorem dominates : u^100000 ≤ 2^u := by
  let w := u/200
  have b := h.big
  have big : 1048576 ≤ w := by unfold w; omega
  have le : 200*w ≤ u := by unfold w; omega
  have sq : u ≤ w^2 := by
    have e : u < 200*(w+1) := by unfold w; omega
    nlinarith
  calc
    _ ≤ (w^2)^100000 := Nat.pow_le_pow_left sq _
    _ = (w^1000)^200 := by rw [← pow_mul,← pow_mul]
    _ ≤ (2^w)^200 := Nat.pow_le_pow_left (dominates_of_large _ big) _
    _ ≤ _ := by rw [← pow_mul,mul_comm w]; exact Nat.pow_le_pow_right (by decide) le

theorem bits_pos : 0 < bits u := pow_pos h.up _

theorem inner_le {a : ℕ} (le : a ≤ 19990) : 2^(u^a) ≤ D := by
  rw [h.exp]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right h.up le)

theorem two_pow : 2^u ≤ D := by simpa using h.inner_le (by decide : 1 ≤ 19990)
theorem small {a : ℕ} (le : a ≤ 100000) : u^a ≤ D :=
  (Nat.pow_le_pow_right h.up le).trans (h.dominates.trans h.two_pow)

theorem ud : u ≤ D := (Nat.lt_two_pow_self (n := u)).le.trans h.two_pow
theorem large : 4294967296 ≤ D := h.big.trans h.ud
theorem dp : 0 < D := h.up.trans_le h.ud
theorem dt : 2 ≤ D := h.two.trans h.ud

theorem outer_eq : outer u D = 2^(u^20000) := by
  rw [outer,h.exp,← pow_mul,bits,← pow_add]

theorem scale : Scale (u^40) (outer u D) := by
  have b := h.big
  refine ⟨le_trans (by omega) (h.u_pow (by decide)),?_,?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right h.up (by decide : 40*1000 ≤ 100000)).trans
      (h.dominates.trans (Nat.pow_le_pow_right (by decide) (h.u_pow (by decide))))
  rw [h.outer_eq,← pow_mul]

omit h in
theorem outer_volume (u D : ℕ) : (outer u D)^u = D^(u^11) := by
  rw [outer,← pow_mul,← pow_succ]

theorem gp : 0 < growth u := by unfold growth; exact h.up.trans_le ((Nat.lt_two_pow_self (n := u)).le.trans (Nat.pow_le_pow_right (by decide) (h.u_pow (by decide))))

theorem gt : 2 ≤ growth u := by
  unfold growth
  exact Nat.le_self_pow (pow_pos h.up _).ne' _

theorem span_small : span u ≤ D := by
  have bd : 1 ≤ u^19993 := Nat.one_le_pow _ _ h.up
  have b := h.big
  unfold span shifts bits
  rw [← pow_add]
  exact (show (u^19993+1)*(4*200) ≤ u^19993*1600 by omega).trans
    ((Nat.mul_le_mul_left _ (by omega : 1600 ≤ u)).trans
      ((pow_succ _ _).symm.le.trans (h.small (by decide))))

theorem order : height u ≤ D := h.inner_le (by decide)
theorem stop_le : stop u ≤ D := h.inner_le (by decide)
theorem growth_le : growth u ≤ D := h.inner_le (by decide)

theorem reach_add : reach u D + reach u D ≤ outer u D := by
  have b : u^9+u^9 ≤ u^10 := h.add_pow 9
  have c := Nat.one_le_pow 9 u h.up
  rw [← two_mul,reach,outer]
  exact (Nat.mul_le_mul_right _ h.dt).trans
    ((pow_succ' _ _).symm.le.trans (Nat.pow_le_pow_right h.dp (by omega)))

end Frame

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}

/-- Volume conditions in the quotient by a short-generated normal subgroup. -/
structure Ready (S : Finset G) (u D : ℕ) : Prop where
  alpha : Alphabet S
  base : (S^201).card ≤ growth u*S.card
  localSize : (S^(D^(4*u))).card ≤ D^(u^3)*S.card
  relative : (S^(reach u D)).card ≤ D^(u^12)*S.card
  absolute : (S^(reach u D)).card < 2^(height u)
  cutoff : ∃ V : ℕ, D^u ≤ V ∧ V ≤ D^(u+2) ∧ (S^(2*V)).card ≤ growth u*(S^V).card

def ReducedGap (u D : ℕ) : Prop := ∀ {G : Type} [Group G] [DecidableEq G] {S : Finset G},
  Ready S u D → ∃ n ≤ u^50, Series (S^(D^4)) n (gen S)

end BGT.Gap
