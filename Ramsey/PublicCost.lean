module

public import Ramsey.Public

@[expose] public section

/-! Counting the block identifiers, row tables and pair tables. -/
namespace Ramsey.Fixed
open Finset Ramsey.Transfer Ramsey.Budget Ramsey.Scales Ramsey.Common
open scoped Classical
noncomputable section

variable {n m j s r : ℕ}

private theorem public_shape {t B d : ℕ}
    (h1 : 2 ≤ B) (hs : s ≤ B) (hd : d ≤ 10*B*B^12)
    (ht : t ≤ B) :
    10*t*(d*s + s*s*d) ≤ B^100 := by
  have hB : s*s ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul hs hs
  have hz : s ≤ B^2 := hs.trans (Nat.le_self_pow (by decide) _)
  have hds := Nat.mul_le_mul hd hz
  have hsd := Nat.mul_le_mul hB hd
  have h2 : 2 ≤ B := h1
  have hp : 0 < B := by omega
  calc
    _ ≤ 10*B*((10*B*B^12)*B^2 + B^2*(10*B*B^12)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) (Nat.add_le_add hds hsd)
    _ = 200 * B^16 := by ring
    _ ≤ B^84 * B^16 := Nat.mul_le_mul_right _ ((by decide : 200 ≤ 2^8).trans
      ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right hp (by decide : 8 ≤ 84))))
    _ = _ := by rw [← pow_add]

theorem public_bound (h : Ready n m j s r) (D : Finset (Sym n)) (hdict : D.card ≤ (n^2)^2) :
    Fintype.card (Book (parameters n m j s r) D) ≤ 2 ^ ell n := by
  let B := base r
  let t := tau n
  let d := 10*j*B^12
  have ht : 256 ≤ t := h.ht
  have hr : 100*r ≤ t := h.hr100
  have hb : t ≤ B := h.htB
  have hn := h.hn
  have hn' : n < 2^t := lt_pow_tau n
  have hs : s ≤ B := h.hsB
  have hd : d ≤ 10*B*B^12 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.hjB)
  have hbits : 10*t*(d*s+s*s*d) ≤ n :=
    (public_shape (by omega : 2 ≤ B) hs hd hb).trans h.hsmall
  have hw : D.card ≤ 2^(4*t) := by
    apply hdict.trans
    rw [← pow_mul, show 4*t = t*(2*2) by omega, pow_mul 2 t]
    exact Nat.pow_le_pow_left hn'.le _
  have hsw : s ≤ 2^(4*t) :=
    hs.trans (Nat.pow_le_pow_right (by decide) (show r ≤ 4*t by omega))
  have hwidth (z : ℕ) (hzw : z ≤ 2^(4*t)) : z * D.card + 1 ≤ 2^(10*t) := by
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt (Nat.mul_le_mul hzw hw)
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hc := h.hL
  have hh : n*t ≤ 8*ell n := hc
  have hn4 : (r*4)*n + (10*t*(d*s)+10*t*(s*s*d)) ≤ ell n := by
    have hrn := Nat.mul_le_mul_right n hr
    rw [Nat.mul_comm t n] at hrn
    rw [← Nat.mul_add]
    rw [Nat.mul_assoc 100 r n] at hrn
    rw [show r*4*n = 4*(r*n) by ring]
    have hn' := Nat.mul_le_mul_left n ht
    omega
  rw [book_card]
  change (B^4)^n * (((s * D.card + 1)^d)^s * (((D.card * D.card + 1)^s)^s)^d) ≤ _
  apply le_trans (b := (B^4)^n * (((2^(10*t))^d)^s * (((2^(10*t))^s)^s)^d))
  · exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (hwidth _ hsw) _) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left (hwidth _ hw) _) _) _))
  · change ((2^r)^4)^n * _ ≤ _
    simp only [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    simpa only [Nat.mul_assoc] using hn4

end
end Ramsey.Fixed
