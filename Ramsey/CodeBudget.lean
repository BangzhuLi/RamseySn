module

public import Ramsey.Scales

@[expose] public section

/-!
# Cost of two small-index group extensions

Use the first group of order above a threshold t along a stabilizer chain.
Its predecessor has order at most t and the step has index at most n.
The remaining extension has index at most B/t. Only the first lift uses
the full n scale, and it requires only one new generator.
-/

namespace Ramsey.Model

open Ramsey.Scales Ramsey.Transfer

set_option autoImplicit false

def baseCost (t : ℕ) := (t+1)*t^(t*t)

def liftCost (t r a b : ℕ) := (r+1) * ((r*t*t)^r * t^(r*a) * (r*t)^(r*b))

def allCost (n B t a d : ℕ) :=
  baseCost t + (baseCost t * liftCost t n d 1) * liftCost B (B/t) a a


private theorem succ_bound {n a : ℕ} (h : n ≤ 2^a) : n+1 ≤ 2^(a+1) := by
  have : 1 ≤ 2^a := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

private theorem base_bound {t d : ℕ} (ht : t ≤ 2^d) :
    baseCost t ≤ 2^(d+1+d*(t*t)) := by
  unfold baseCost
  rw [pow_add 2 (d+1), pow_mul 2 d]
  exact Nat.mul_le_mul (succ_bound ht) (Nat.pow_le_pow_left ht _)

private theorem lift_bound {t r a b d e : ℕ} (ht : t ≤ 2^d) (hr : r ≤ 2^e) :
    liftCost t r a b ≤ 2^(e+1+((e+d+d)*r + d*(r*a) + (e+d)*(r*b))) := by
  have hrt : r*t ≤ 2^(e+d) := by rw [pow_add]; exact Nat.mul_le_mul hr ht
  have hrt' : r*t*t ≤ 2^(e+d+d) := by rw [pow_add]; exact Nat.mul_le_mul hrt ht
  rw [pow_add 2 (e+1), pow_add 2 ((e+d+d)*r + d*(r*a)), pow_add 2 ((e+d+d)*r),
    pow_mul 2 (e+d+d), pow_mul 2 d, pow_mul 2 (e+d)]
  exact Nat.mul_le_mul (succ_bound hr) (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left hrt' _) (Nat.pow_le_pow_left ht _))
    (Nat.pow_le_pow_left hrt _))

private theorem first_bound {n T t d : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (ht : t ≤ 2^d) (hn' : n ≤ 2^T) (hd : d^2 ≤ T) :
    liftCost t n d 1 ≤ 2^(8*(n*T)) := by
  have hd' : d ≤ T := by nlinarith
  have h1 : T+1 ≤ 2*(n*T) := by have := Nat.le_mul_of_pos_left T hn; omega
  have h2 : (T+d+d)*n ≤ 3*(n*T) := by
    refine (Nat.mul_le_mul_right n (show T+d+d ≤ 3*T by omega)).trans_eq ?_
    ring
  have h3 : d*(n*d) ≤ n*T := by
    rw [show d*(n*d) = n * d^2 by ring]
    exact Nat.mul_le_mul_left n hd
  have h4 : (T+d)*(n*1) ≤ 2*(n*T) := by
    rw [mul_one]
    refine (Nat.mul_le_mul_right n (show T+d ≤ 2*T by omega)).trans_eq ?_
    ring
  exact (lift_bound ht hn').trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem second_bound {n T B t : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hB : B ≤ 2^(2*T)) (hn' : n ≤ 2^T) (hr : B/t * T^2 ≤ n) :
    liftCost B (B/t) (2*T) (2*T) ≤ 2^(17*(n*T)) := by
  let r := B/t
  have hr' : r ≤ n := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hT)).trans hr
  have hr₁ : r*T ≤ n := by
    have ht : T ≤ T^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hT
    exact (Nat.mul_le_mul_left r ht).trans hr
  have h1 : T+1 ≤ 2*(n*T) := by have := Nat.le_mul_of_pos_left T hn; omega
  have h2 : (T+2*T+2*T)*r ≤ 5*(n*T) := by
    refine (Nat.mul_le_mul_left _ hr').trans_eq ?_
    ring
  have h3 : (2*T)*(r*(2*T)) ≤ 4*(n*T) := by
    rw [show (2*T)*(r*(2*T)) = 4*(r*T*T) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr₁)
  have h4 : (T+2*T)*(r*(2*T)) ≤ 6*(n*T) := by
    rw [show (T+2*T)*(r*(2*T)) = 6*(r*T*T) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr₁)
  exact (lift_bound hB (hr'.trans hn')).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- The three factors fit into a budget of 256 times log₂(n!). -/
theorem cost_bound {n B t d : ℕ} (hn : 16 ≤ n) (hB : B ≤ 2^(2*tau n))
    (ht : t ≤ 2^d) (hd : d^2 ≤ tau n) (htn : t*t ≤ n)
    (hr : B/t*(tau n)^2 ≤ n) :
    allCost n B t (2*tau n) d ≤ 2^(256 * ell n) := by
  let T := tau n
  have hT : 1 ≤ T := by unfold T tau; omega
  have hn' : 1 ≤ n := by omega
  have hbase : baseCost t ≤ 2^(3*(n*T)) := by
    have h1 : d ≤ T := by unfold T; nlinarith
    have h2 : d*(t*t) ≤ n*T := (Nat.mul_le_mul h1 htn).trans_eq (mul_comm _ _)
    have h3 := Nat.le_mul_of_pos_left T hn'
    exact (base_bound ht).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hfirst := first_bound hn' hT ht (lt_pow_tau n).le hd
  have hsecond := second_bound hn' hT hB (lt_pow_tau n).le hr
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul hbase hfirst) hsecond
  rw [←pow_add, ←pow_add] at hprod
  have hsmall : baseCost t ≤ 2^(3*(n*T) + 8*(n*T) + 17*(n*T)) :=
    hbase.trans (Nat.pow_le_pow_right (by decide) (by omega))
  unfold allCost
  refine (Nat.add_le_add hsmall hprod).trans ?_
  rw [← mul_two, ←pow_succ]
  have hnt : n*T ≤ 8*ell n := ell_lower hn
  have hnT := Nat.mul_pos hn' hT
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For every sufficiently large degree, take the predecessor threshold
t = τ(n)^40. The second extension then has index at most n/τ(n)^10. -/
theorem cost_eventually :
    ∃ N : ℕ, ∀ n ≥ N, let B := n * (tau n)^30;
      ∃ t a d : ℕ, 2 ≤ t ∧ B ≤ 2^a ∧ t ≤ 2^d ∧
        allCost n B t a d ≤ 2^(256 * ell n) := by
  obtain ⟨M,hM⟩ := polylog (K := 40^2) (D := 2)
  obtain ⟨N,hN⟩ := polylog (K := 1) (D := 80)
  refine ⟨16 + N + 2^M, fun n hn => ?_⟩
  have hn₀ : 16 + N ≤ n := (Nat.le_add_right _ _).trans hn
  let T := tau n
  let B := n*T^30
  let t := T^40
  let d := 40 * tau T
  have hT : 2 ≤ T := by unfold T tau; omega
  have hT' : 1 ≤ T := by omega
  have hN' : T^80 ≤ n := by
    have := hN n (by omega)
    rwa [one_mul] at this
  have hsize : T^30 ≤ n := (Nat.pow_le_pow_right hT' (by decide : 30 ≤ 80)).trans hN'
  have hB : B ≤ 2^(2*T) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (lt_pow_tau _).le (hsize.trans (lt_pow_tau _).le)
  have ht : t ≤ 2^d := by
    unfold d t
    rw [mul_comm 40, pow_mul]
    exact Nat.pow_le_pow_left (lt_pow_tau _).le _
  have hd : d^2 ≤ T := by
    have hM' : M ≤ T := by
      have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^M ≤ n)
      unfold T tau
      omega
    unfold d
    rw [mul_pow]
    exact hM T hM'
  have ht' : 2 ≤ t := hT.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hT' (by decide : 1 ≤ 40))
  have htn : t*t ≤ n := by
    unfold t
    rw [← pow_add]
    exact hN'
  have hr : B/t*T^2 ≤ n := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos hT' : 0 < T^30)
    calc
      _ = B/t * T^32 := by rw [mul_assoc, ←pow_add]
      _ ≤ B/t * t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT' (by decide : 32 ≤ 40))
      _ ≤ B := Nat.div_mul_le_self B t
  exact ⟨t, 2*T, d, ht', hB, ht, cost_bound (by omega) hB ht hd htn hr⟩

end Ramsey.Model
