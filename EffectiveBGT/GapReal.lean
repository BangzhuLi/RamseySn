module
public import EffectiveBGT.GapScale
public import Mathlib.CategoryTheory.Category.Init

/-! Interpolating the discrete absolute gap at arbitrary real logarithms. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Real

set_option exponentiation.threshold 20000

/-- 2^u dominates the powers needed for the rotation recurrence. -/
theorem dominates_of_large (u : ℕ) (big : 1048576 ≤ u) : u^1000 ≤ 2^u := by
  induction u, big using Nat.le_induction with
  | base =>
    rw [show 1048576 = 2^20 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ u hu ih =>
    have lo : 1048576 ≤ (u:ℝ) := by exact_mod_cast hu
    have e : (10001/10000:ℝ)^1000 ≤ 2 := by norm_num
    have g : ((u:ℝ)+1)^1000 ≤ 2*(u:ℝ)^1000 := by
      calc
        _ ≤ ((10001/10000:ℝ)*u)^1000 := by gcongr; linarith
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right e (by positivity)
    rw [pow_succ' (2:ℕ) u]
    exact (by exact_mod_cast g : (u+1)^1000 ≤ 2*u^1000).trans (Nat.mul_le_mul_left _ ih)

def exponent (R : ℕ) : ℝ := (log (R:ℝ))^((1:ℝ)/500) / 4194304

theorem interpolate {R : ℕ} (big : 16 ≤ R) (high : 1/2 < exponent R) :
    ∃ u L : ℕ, Scale u L ∧ L^20000 ≤ R ∧
      (R:ℝ)^(1+17*exponent R) ≤ ((L^u:ℕ):ℝ) := by
  have one : 1 < (R:ℝ) := by exact_mod_cast (show 1 < R by omega)
  have rp : 0 < (R:ℝ) := by linarith
  have rl := log_pos one
  let b := (log (R:ℝ))^((1:ℝ)/500)
  have e : b^500 = log (R:ℝ) := by
    rw [← Real.rpow_mul_natCast rl.le,show (1:ℝ)/500*((500:ℕ):ℝ)=1 by norm_num,rpow_one]
  change 1/2 < b/4194304 at high
  have bp : 0 < b := by linarith
  let u := ⌊(49/50:ℝ)*b⌋₊
  let L := 2^(u^500)
  have upper : (u:ℝ) ≤ 49/50*b := Nat.floor_le (by positivity)
  have lower : (49/50:ℝ)*b < u+1 := Nat.lt_floor_add_one _
  have ul : 1048576 ≤ (u:ℝ) := by linarith only [high,lower]
  have hu : 1048576 ≤ u := by exact_mod_cast ul
  have h : Scale u L := ⟨hu,dominates_of_large _ hu,rfl⟩
  have lp : 0 < (L:ℝ) := Nat.cast_pos.mpr h.lp
  have ll : log (L:ℝ) = (u:ℝ)^500 * log 2 := by
    rw [h.exp,Nat.cast_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat]
  have l2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l2' : 1/2 ≤ log 2 := by
    have t := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at t
    linarith
  refine ⟨u,L,h,?_,?_⟩
  · have a : (20000:ℝ)*(49/50:ℝ)^500 ≤ 1 := by norm_num
    have v : (L:ℝ)^20000 ≤ R := by
      rw [← Real.log_le_log_iff (by positivity) rp,log_pow,ll,Nat.cast_ofNat]
      calc
        _ ≤ 20000*((49/50:ℝ)*b)^500 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact (mul_le_of_le_one_right (by positivity) l2).trans
            (pow_le_pow_left₀ (by positivity) upper _)
        _ ≤ _ := by
          rw [mul_pow,← mul_assoc,e]
          exact mul_le_of_le_one_left rl.le a
    exact_mod_cast v
  have b1 : b ≤ 1021/1000*u := by linarith only [ul,lower]
  have cap : log (R:ℝ) ≤ 40000*(u:ℝ)^500 := by
    rw [← e]
    apply (pow_le_pow_left₀ bp.le b1 500).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have price : 1+17*exponent R ≤ (u:ℝ)/100000 := by
    change 1+17*(b/4194304) ≤ _
    linarith only [b1,ul]
  rw [Nat.cast_pow,← Real.log_le_log_iff (Real.rpow_pos_of_pos rp _) (by positivity),
    Real.log_rpow rp,log_pow,ll]
  calc
    _ ≤ (u:ℝ)/100000 * (40000*(u:ℝ)^500) :=
      mul_le_mul price cap rl.le (by positivity)
    _ ≤ (u:ℝ) * ((u:ℝ)^500*(1/2)) := by
      linarith only [show 0 ≤ (u:ℝ)^501 by positivity]
    _ ≤ _ := by gcongr

end BGT.Gap
