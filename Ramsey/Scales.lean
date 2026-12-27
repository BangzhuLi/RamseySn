module

public import Ramsey.Transfer

@[expose] public section

/-!
# Uniform scales for the linear bound

All logarithms in this module are integer base-two logarithms. The constants
in the exponent budget will be chosen independently of the clique size
multiplier. The degree threshold may depend on that multiplier.
-/

namespace Ramsey.Scales
open Ramsey.Transfer
set_option autoImplicit false

/-- A slightly padded bit width, fixed before choosing any sample. -/
def tau (n : ℕ) : ℕ := Nat.log 2 n + 2

theorem lt_pow_tau (n : ℕ) : n < 2 ^ tau n := by
  exact Nat.lt_pow_of_log_lt (by decide) (by unfold tau; omega)

private theorem square_le_exp (x : ℕ) (h : 4 ≤ x) : x ^ 2 ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rw [pow_succ 2 x]
    nlinarith

/-- A finite proof that powers of log are eventually dominated by the
argument. This also works for exponents too large for numerical expansion. -/
theorem polylog {K D : ℕ} :
    ∃ N : ℕ, ∀ x ≥ N, K * (tau x) ^ D ≤ x := by
  let A := K + 3 * D + 4
  refine ⟨2 ^ (2 ^ A), ?_⟩
  intro x hx
  let l := Nat.log 2 x
  let u := Nat.log 2 l
  have hl : 2 ^ A ≤ l := Nat.le_log_of_pow_le (by decide) hx
  have hu : A ≤ u := Nat.le_log_of_pow_le (by decide) hl
  have h4 : 4 ≤ u := by unfold A at hu; omega
  have hlu : u^2 ≤ l :=
    (square_le_exp u h4).trans (Nat.pow_log_le_self _ (by
      have : 0 < 2 ^ A := Nat.pow_pos (by decide)
      omega))
  have hcost : K + (u+2)*D ≤ l := by
    have hd : (K+3*D+4)*u ≤ u*u := Nat.mul_le_mul_right _ hu
    have hh : K+2*D ≤ (K+2*D)*u := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have hwidth : tau x ≤ 2 ^ (u+2) := by
    have hlt : l < 2 ^ (u+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hp : 1 ≤ 2 ^ (u+1) := Nat.pow_pos (by decide)
    change l + 2 ≤ 2 ^ (u+1+1)
    rw [pow_succ]
    omega
  calc
    _ ≤ 2 ^ K * (2 ^ (u+2)) ^ D :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hwidth _)
    _ = 2 ^ (K + (u+2)*D) := by rw [pow_add 2 K, pow_mul]
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hcost
    _ ≤ x := Nat.pow_log_le_self _ (by
      have : 0 < 2 ^ (2^A) := Nat.pow_pos (by decide)
      omega)

theorem polylog_linear (K D : ℕ) :
    ∃ R : ℕ, ∀ j ≥ 1, K * (tau j)^D ≤ R*j := by
  obtain ⟨N,h⟩ := polylog (K := K) (D := D)
  refine ⟨K * (tau N)^D + 1, ?_⟩
  intro j hj
  by_cases hn : N ≤ j
  · exact (h _ hn).trans (Nat.le_mul_of_pos_left j (by omega))
  have he : tau j ≤ tau N :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega : j ≤ N)) _
  have hh := Nat.mul_le_mul_left K (Nat.pow_le_pow_left he D)
  exact hh.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hj))

theorem ell_upper (n : ℕ) : ell n ≤ n * tau n := by
  have h := (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (lt_pow_tau n).le n)
  rw [← pow_mul, mul_comm (tau n)] at h
  exact (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow (by decide) _)

theorem ell_lower {n : ℕ} (hn : 16 ≤ n) : n * tau n ≤ 8 * ell n := by
  let h := n / 2
  have hh : h ≤ n := by unfold h; omega
  have hp : h ≠ 0 := by unfold h; omega
  have hh' : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hlog : tau n ≤ 4 * Nat.log 2 h := by
    unfold tau h
    rw [Nat.log_div_base]
    omega
  have hfac : 2 ^ (Nat.log 2 h * (n - h)) ≤ n.factorial := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp) _).trans
      ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)).trans
        (Nat.factorial_mul_pow_sub_le_factorial hh))
  calc
    _ ≤ 2 * (n-h) * (4 * Nat.log 2 h) :=
      Nat.mul_le_mul (by unfold h; omega) hlog
    _ = 8 * (Nat.log 2 h * (n-h)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_log_of_pow_le (by decide) hfac)

theorem tee_upper (n : ℕ) : tee n ≤ 2 * tau n := by
  have h := (ell_upper n).trans
    (Nat.mul_le_mul (lt_pow_tau n).le (Nat.lt_two_pow_self.le : tau n ≤ 2 ^ tau n))
  rw [← pow_add, ← two_mul] at h
  exact (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow (by decide) _)

/-- Finite scale conditions supplied to the packet construction. -/
structure Ready (n m j s r : ℕ) : Prop where
  hn : 16 ≤ n
  hj : 1 ≤ j
  hs : 1 ≤ s
  ht : 256 ≤ tau n
  hm : n ≤ m
  hM : m < 2^(4 * tau n)
  hL : n * tau n ≤ 8 * ell n
  hr : 1 ≤ r
  hr4 : r^4 ≤ tau n
  htB : tau n ≤ 2^r
  hjB : j ≤ 2^r
  hsB : s ≤ 2^r
  hsmall : (2^r)^100 ≤ n
  hr100 : 100*r ≤ tau n

end Ramsey.Scales
