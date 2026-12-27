module
public import EffectiveBGT.Packing

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Spectral
set_option exponentiation.threshold 1600

theorem densityScale_le (K : Budget) :
    densityScale K (1/1000) ≤ 2^44 * testLength K ^ 2 * (131072 * unitCost K) := by
  let p := (testLength K:ℝ)
  let u := 131072 * (unitCost K:ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast testLength_pos K
  have hu : 1 ≤ u := by
    have a : 1 ≤ (unitCost K:ℝ) := by exact_mod_cast unit_pos K
    unfold u; linarith
  have up : 0 < u := by linarith
  have ps : 1 ≤ p^2 := one_le_pow₀ hp
  have bu : 1 ≤ p^2*u := one_le_mul_of_one_le_of_one_le ps hu
  have s : stretch K * scale K = 1000000 * (u⁻¹ + 32*p*u + 1024*p^2*u) := by
    change 1000000 * (1 + 32*p/(u⁻¹)^2 + (32*p/(u⁻¹)^2*u⁻¹)^2) * u⁻¹ = _
    field_simp
    ring
  have z := (stretch_spec K).1
  have w := scale_pos K
  have a := Nat.ceil_lt_add_one (by positivity :
    0 ≤ 10 * stretch K * scale K / (1/1000))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [densityScale,Nat.cast_add,Nat.cast_one]
  push_cast
  change _ ≤ (17592186044416:ℝ) * p^2 * u
  rw [mul_assoc 10,s] at a ⊢
  linarith only [a,bu,inv_le_one_of_one_le₀ hu,
    mul_le_mul_of_nonneg_right (show p ≤ p^2 by nlinarith) up.le]

theorem demand_le (K : Budget) :
    demand K (densityScale K (1/1000)) ≤ 2^723 * param K^211 * branch K^136 := by
  unfold demand
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 5 ≤ 2^3)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (densityScale_le K))))).trans_eq
  unfold extra testLength cutoffD H spread unitCost
  ring

/-- Absorb integer rounding before taking an eighth root. -/
theorem resolution_le (K : Budget) :
    precision (branch K) (resolution K (densityScale K (1/1000))) ≤
      2^725 * param K^211 * branch K^136 := by
  let b := branch K
  let k := param K
  let n := densityScale K (1/1000)
  let d := resolution K n
  have hk : 0 < k := param_pos K
  have hb : 0 < b := branch_pos K
  have bk : b ≤ k := branch_le K
  change b^240*d^32 ≤ 2^725*k^211*b^136
  by_cases sm : d ≤ 33
  · rw [show 240 = 136 + 104 from rfl, pow_add,mul_assoc,mul_comm (b^136)]
    apply Nat.mul_le_mul_right
    rw [mul_comm]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left sm _).trans (by decide))
      ((Nat.pow_le_pow_left bk _).trans (Nat.pow_le_pow_right hk (by decide)))
  have m : b^240*(d-1)^32 ≤ 2^723*k^211*b^136 := by
    by_contra! h
    have e : d ≤ d-1 := Nat.find_min' (resolution_exists K n)
      ⟨by omega,(demand_le K).trans h.le⟩
    omega
  have a := Nat.pow_le_pow_left (show 32*d ≤ 33*(d-1) by omega) 32
  rw [mul_pow,mul_pow] at a
  have u := a.trans (Nat.mul_le_mul_right _ (by decide : 33^32 ≤ 32^32*4))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (32:ℕ)^32 by decide)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ u).trans
  calc
    _ = 32^32*4*(b^240*(d-1)^32) := by ring
    _ ≤ 32^32*4*(2^723*k^211*b^136) := Nat.mul_le_mul_left _ m
    _ = _ := by ring

def bits (k b : ℕ) := 768*2^99 * k^40 * b^89

theorem log_cells {k b d : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (bk : b ≤ k)
    (le : precision b d ≤ 2^725*k^211*b^136) :
    k^5*b^18 * cellCount (k^6*b^51) b d ≤ 2^bits k b := by
  let l := 16 * (k^6*b^51) * d^2
  have kp : 0 < k := by omega
  have c : b^13*d^4 ≤ 2^91*k^27 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 136)
    calc
      _ = precision b d := by unfold precision; ring
      _ ≤ _ := le
      _ ≤ 2^728*k^216*b^136 := by gcongr <;> omega
      _ = _ := by ring
  have size : l*l ≤ 2^99*k^39*b^89 := by
    calc
      _ = 256*k^12*b^89*(b^13*d^4) := by unfold l; ring
      _ ≤ 256*k^12*b^89*(2^91*k^27) := Nat.mul_le_mul_left _ c
      _ = _ := by ring
  have ll : l ≤ 2^50*k^20*b^45 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [sq]
    exact size.trans (by
      rw [show (2^50*k^20*b^45)^2 = 2^100*k^40*b^90 by ring]
      gcongr <;> omega)
  have base : 2*(k^6*b^51)*(precision b d*l)+1 ≤ 2^777*k^469 := by
    have v : 2*(k^6*b^51)*(precision b d*l) ≤ 2^776*k^469 := by
      apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk 51)))
        (Nat.mul_le_mul (le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk 136)))
          (ll.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk 45))))).trans_eq
      ring
    exact (Nat.add_le_add v (show 0 < 2^776*k^469 by positivity)).trans_eq (by ring)
  have ub : k ≤ 2^(k-1) := by have := Nat.lt_two_pow_self (n := k-1); omega
  have u : 2^777*k^469 ≤ 2^(730*k) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub 469)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have w : k^5*b^18 ≤ 2^(23*k) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left ub _) (Nat.pow_le_pow_left (bk.trans ub) _)).trans
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul w (Nat.pow_le_pow_left (base.trans u) (l*l))).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have z : 0 < 2^99*k^39*b^89 := by positivity
  apply (Nat.add_le_add (show 23*k ≤ 23*k*(2^99*k^39*b^89) from Nat.le_mul_of_pos_right _ z)
    (Nat.mul_le_mul_left _ size)).trans
  rw [← add_mul,← add_mul]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by decide : 23+730 ≤ 768))).trans_eq
    (by unfold bits; ring)

theorem packing_exponent (K : Budget) :
    Nat.clog 2 (packingCount K) ≤ bits (param K) (branch K) :=
  Nat.clog_le_of_le_pow (log_cells (param_two K) (branch_pos K) (branch_le K) (resolution_le K))

/-- The uniform estimate used when the cover has no reduced growth rate. -/
theorem packing_exponent_uniform (K : Budget) :
    Nat.clog 2 (packingCount K) ≤ param K ^ 260 := by
  have c : 768*2^99 ≤ param K ^ 131 :=
    (by decide : 768*2^99 ≤ 2^131).trans (Nat.pow_le_pow_left (param_two K) _)
  apply (packing_exponent K).trans
  unfold bits
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ c)
    (Nat.pow_le_pow_left (branch_le K) 89)).trans_eq (by ring)

theorem packingCount_le (K : Budget) : packingCount K ≤ 2^(param K ^ 260) :=
  (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (packing_exponent_uniform K))

end BGT.Local.Paths
