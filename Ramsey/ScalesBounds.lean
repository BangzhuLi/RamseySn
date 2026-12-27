module

public import Ramsey.Scales

@[expose] public section

/-!
# Choosing the dyadic scale and paying the global dictionary budget

The rank is bounded linearly in the layer parameter. The number of rows
is permitted to be far larger and is absorbed in a separate dyadic scale.
-/

namespace Ramsey.Scales
open Ramsey.Transfer
set_option autoImplicit false

/-- A uniform dyadic scale for *all* layers at degree n. -/
def bandLog (c d n : ℕ) := (c+6) * (256 * tau (tau n))^(d+1)

theorem bandLog_quartic (c d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (bandLog c d n)^4 ≤ tau n := by
  obtain ⟨N,hN⟩ := polylog (K := ((c+6)*256^(d+1))^4) (D := (d+1)*4)
  refine ⟨2^N, fun n hn => ?_⟩
  have he := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hh := hN (tau n) (by unfold tau; omega)
  unfold bandLog
  rw [mul_pow 256, ← mul_assoc, mul_pow, ← pow_mul]
  exact hh

theorem bandLog_large (c d n : ℕ) :
    6 * (256 * tau (tau n)) + c * (256 * tau (tau n)) ^ d ≤ bandLog c d n := by
  let b := 256 * tau (tau n)
  have hb : 1 ≤ b := by unfold b tau; omega
  have h1 : 1 ≤ b^d := Nat.pow_pos hb
  have h2 : b^d ≤ b^(d+1) := Nat.pow_le_pow_right hb (by omega)
  have h3 : b ≤ b^(d+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left b h1
  unfold bandLog
  rw [Nat.add_mul, Nat.add_comm (c * _)]
  exact Nat.add_le_add (Nat.mul_le_mul_left 6 h3) (Nat.mul_le_mul_left c h2)

theorem bandLog_width (c d n : ℕ) : 6 ≤ bandLog c d n := by
  have h := bandLog_large c d n
  have ht : 1 ≤ tau (tau n) := by unfold tau; omega
  omega

theorem bandLog_small {c d n : ℕ} (hq : (bandLog c d n)^4 ≤ tau n) :
    (2 ^ (bandLog c d n))^100 ≤ n ∧ 100 * bandLog c d n ≤ tau n := by
  let r := bandLog c d n
  have hr : 6 ≤ r := bandLog_width c d n
  have hc : 102 * r ≤ tau n := by
    have h : 102 ≤ r ^ 3 := (show 102 ≤ (6:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hr 3)
    exact (Nat.mul_le_mul_right r h).trans ((pow_succ r 3).symm.le.trans hq)
  have h' : r * 100 ≤ Nat.log 2 n := by unfold tau at hc; omega
  constructor
  · rw [← pow_mul]
    exact Nat.pow_le_of_le_log (by
      intro hz
      rw [hz, Nat.log_zero_right] at h'
      omega) h'
  · change 100 * r ≤ _
    omega

theorem bandLog_rows {c d n j mult : ℕ} (hj : j ≤ 128 * tee n)
    (hmult : mult ≤ 2 ^ (c * tau j ^ d)) :
    tau n ≤ 2^bandLog c d n ∧ j ≤ 2^bandLog c d n ∧
    4*j^3*mult ≤ 2^bandLog c d n := by
  let b := 256 * tau (tau n)
  have ht : 1 ≤ tau (tau n) := by unfold tau; omega
  have hjt : tau j ≤ b := by
    have ho : j ≤ 2^(8 + tau (tau n)) := by
      calc
        _ ≤ 128 * (2 * tau n) := hj.trans (Nat.mul_le_mul_left _ (tee_upper n))
        _ = 2^8 * tau n := by ring
        _ ≤ 2^8 * 2^tau (tau n) := Nat.mul_le_mul_left _ (lt_pow_tau _).le
        _ = _ := (pow_add _ _ _).symm
    have hlog := Nat.log_mono_right (b := 2) ho
    rw [Nat.log_pow (by decide)] at hlog
    change Nat.log 2 j + 2 ≤ 256 * tau (tau n)
    omega
  have hlarge : 6 * b + c * b ^ d ≤ bandLog c d n := bandLog_large c d n
  have hb : 2 ≤ b := by unfold b; omega
  have hsmall : tau (tau n) ≤ bandLog c d n := by unfold b at hlarge; omega
  have hj' : tau j ≤ bandLog c d n := by omega
  refine ⟨(lt_pow_tau _).le.trans (Nat.pow_le_pow_right (by decide) hsmall),
    (lt_pow_tau _).le.trans (Nat.pow_le_pow_right (by decide) hj'), ?_⟩
  have hcost : 2 + tau j * 3 + c * tau j ^ d ≤ bandLog c d n := by
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hjt d)
    omega
  calc
    _ ≤ 2 ^ 2 * (2 ^ tau j)^3 * 2 ^ (c * tau j ^ d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (lt_pow_tau j).le _)) hmult
    _ = 2 ^ (2 + tau j * 3 + c * tau j ^ d) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hcost

theorem ready {C n j c d mult : ℕ} (hC : 1 ≤ C) (hCn : C ≤ n) (hn : 16 ≤ n)
    (ht : 256 ≤ tau n) (hq : (bandLog c d n)^4 ≤ tau n)
    (hj : 1 ≤ j) (hjt : j ≤ 128 * tee n) (hmult : 1 ≤ mult)
    (hml : mult ≤ 2 ^ (c * tau j ^ d)) :
    Ready n (C * ell n) j (4*j^3*mult) (bandLog c d n) := by
  have hlow := ell_lower hn
  have hnℓ : n ≤ ell n := by
    have : n*8 ≤ n*tau n := Nat.mul_le_mul_left n (by omega)
    omega
  have hM : C * ell n < 2^(4 * tau n) := by
    have hh : n < 2 ^ tau n := lt_pow_tau n
    have ht' : tau n < 2 ^ tau n := Nat.lt_two_pow_self
    calc
      _ ≤ n * (n * tau n) := Nat.mul_le_mul hCn (ell_upper n)
      _ < 2 ^ tau n * (2 ^ tau n * 2 ^ tau n) :=
        Nat.mul_lt_mul_of_lt_of_le hh (Nat.mul_le_mul hh.le ht'.le) (Nat.mul_pos (by omega) (by omega))
      _ = 2 ^ (tau n + (tau n + tau n)) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨htb,hjb,hsb⟩ := bandLog_rows hjt hml
  obtain ⟨hsmall,h100⟩ := bandLog_small hq
  have hs : 1 ≤ 4*j^3*mult := Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos hj)) hmult
  exact ⟨hn,hj,hs,ht, hnℓ.trans (Nat.le_mul_of_pos_left _ hC), hM, hlow,
    (show 1 ≤ 6 by decide).trans (bandLog_width _ _ _), hq,htb,hjb,hsb,hsmall,h100⟩

/-- The size bound works before selecting any numerical constant in the
container exponent. -/
theorem size_eventually (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j ≤ 128 * tee n, 256 * j ^ 15 * (C * ell n) ≤ n^2 := by
  obtain ⟨N,hN⟩ := polylog (K := 256 * 256^15 * C) (D := 16)
  refine ⟨N, fun n hn j hj => ?_⟩
  calc
    _ ≤ 256 * (256*tau n)^15 * (C * (n*tau n)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hj.trans ((Nat.mul_le_mul_left _ (tee_upper n)).trans_eq (by ring))) _))
        (Nat.mul_le_mul_left _ (ell_upper n))
    _ = (256 * 256^15 * C * (tau n)^16) * n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (hN n hn)
    _ = n^2 := (pow_two _).symm

private theorem dictionary_field {n : ℕ} (hn : 16 ≤ n) (hle : n ≤ ell n) :
    n.factorial * (n^2 + 1) ≤ 2^(20*ell n) := by
  have ht : tau n ≤ 8*ell n :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans (ell_lower hn)
  have h1 : ell n + 1 + tau n * 2 + 1 ≤ 20 * ell n := by omega
  have hp : 0 < (2 : ℕ)^(tau n * 2) := Nat.pow_pos (by decide)
  have hh := Nat.pow_le_pow_left (lt_pow_tau n).le 2
  rw [← pow_mul] at hh
  have hh' : n^2 + 1 ≤ 2^(tau n*2 + 1) := by rw [pow_succ 2]; omega
  have hf : n.factorial ≤ 2^(ell n + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  calc
    _ ≤ 2^(ell n + 1) * 2^(tau n*2 + 1) := Nat.mul_le_mul hf hh'
    _ = 2^(ell n + 1 + tau n*2 + 1) := by rw [← pow_add, ← add_assoc]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h1

private theorem action_cost {n : ℕ} (hn : 16 ≤ n) :
    (n*n^2*n^2)^n ≤ 2^(40*ell n) := by
  calc
    _ = (n^5)^n := by rw [show n*n^2*n^2 = n^5 by ring]
    _ ≤ ((2^tau n)^5)^n := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (lt_pow_tau n).le 5) _
    _ = 2^(5 * (n * tau n)) := by
      rw [← pow_mul, ← pow_mul, show tau n * (5 * n) = 5 * (n * tau n) by ring]
    _ ≤ 2^(5 * (8 * ell n)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (ell_lower hn))
    _ = 2^(40 * ell n) := by rw [← mul_assoc]; rfl

def exponent (R : ℕ) : ℕ := 21*R + 1516386

/-- The full exponent budget for `Reduction.Layer`. -/
theorem dictionary_cost {R j n rank numTypes : ℕ}
    (hn : 16 ≤ n) (hle : n ≤ ell n) (hj : 1 ≤ j)
    (hr : rank ≤ R*j) (ht : numTypes ≤ 2^ell n) :
    ((rank+1) * (numTypes * (n*n^2*n^2)^n *
      (n.factorial * (n^2+1))^rank)) * 2^(ell n + 1516344*j*ell n) ≤
    2^(exponent R * j * ell n) := by
  have hr' : rank+1 ≤ 2 ^ rank := Nat.lt_two_pow_self
  have hcost : rank + (ell n + 40*ell n + 20*ell n*rank) +
      (ell n + 1516344*j*ell n) ≤ exponent R * j * ell n := by
    have h1 := Nat.mul_le_mul_right (ell n) hr
    have h2 := Nat.le_mul_of_pos_left (ell n) hj
    have h3 := Nat.le_mul_of_pos_right rank (by omega : 0 < ell n)
    unfold exponent
    nlinarith
  calc
    _ ≤ (2^rank * (2^ell n * 2^(40*ell n) * (2^(20*ell n))^rank)) *
        2^(ell n + 1516344*j*ell n) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hr' (Nat.mul_le_mul
        (Nat.mul_le_mul ht (action_cost hn))
        (Nat.pow_le_pow_left (dictionary_field hn hle) rank)))
    _ = 2 ^ (rank + (ell n + 40*ell n + 20*ell n*rank) +
        (ell n + 1516344*j*ell n)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hcost

end Ramsey.Scales
