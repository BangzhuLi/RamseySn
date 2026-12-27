module

public import Ramsey.Common
public import Ramsey.Scales

@[expose] public section

/-! Explicit choices at a fixed scale. The same integer data control both
the common sample and the local decoders. -/
namespace Ramsey.Fixed
open Finset Ramsey.Transfer Ramsey.Budget Ramsey.Scales Ramsey.Common
open scoped Classical
noncomputable section

variable {n m j s r : ℕ}

def base (r : ℕ) := 2^r
def cutoff (m r : ℕ) := m / (base r)^7 + 1

def parameters (n m j s r : ℕ) : Parameters where
  r := r
  bands := 8*r
  τ := tau n
  ν := tau n
  q := (base r)^4
  z := 2*m / (base r)^4
  s := s
  U := 100 * tau n * m / (base r)^12 + 1
  d := 10 * j * (base r)^12
  u := (base r)^12

lemma div_upper (x y : ℕ) : (x/y + 1)*y ≤ x + y := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

lemma div_lower (x y : ℕ) (hy : 0 < y) : x ≤ (x/y+1)*y := by
  rw [Nat.add_mul, Nat.one_mul]
  have h := Nat.mod_add_div x y
  rw [Nat.mul_comm y] at h
  have := Nat.mod_lt x hy
  omega

theorem ready_good (h : Ready n m j s r) :
    Good (parameters n m j s r) n m j (base r) (cutoff m r) := by
  have ht := h.ht
  have htB : tau n ≤ base r := h.htB
  have hb : 3 ≤ base r := by omega
  have h0 : 0 < base r := by omega
  have h12 : (base r)^12 ≤ m :=
    (Nat.pow_le_pow_right h0 (by decide : 12 ≤ 100)).trans (h.hsmall.trans h.hm)
  have hq : s ≤ (base r)^4 := h.hsB.trans (Nat.le_self_pow (by decide) _)
  have htail := tail_slack m (base r) (tau n) ((base r)^4) s
    (100 * tau n * m / (base r)^12 + 1) hb htB le_rfl h.hsB h12 (div_upper _ _)
  have ht' := h.hr100
  have hn := h.hn
  refine ⟨?_, h.hs, h.hsB, h.hjB, rfl, h.htB, ?_, ?_, rfl, lt_pow_tau n, h.hM,
    Nat.succ_pos _, div_lower _ _ (by exact pow_pos h0 _), rfl, rfl, h12, rfl,
    div_lower _ _ (by exact pow_pos h0 _), rfl⟩
  · exact ⟨by omega, h.hj, h.hr, pow_pos h0 _, le_rfl, h.hr4, le_rfl, le_rfl,
      hq, Nat.div_mul_le_self _ _, htail, h.hL⟩
  · change r ≤ tau n
    omega
  · exact (by decide : 16 ≤ 256).trans ht

theorem balanced (h : Ready n m j s r) (A : Finset (Sym n)) (hm : A.card = m) :
    ∃ block : Fin n → Fin (parameters n m j s r).q, ∀ b y,
      Ramsey.Frequencies.low A block (cutoff m r) b y ≤ (parameters n m j s r).z := by
  have ht := h.ht
  have htB : tau n ≤ base r := h.htB
  have hb : 6 ≤ base r := by omega
  have hp : 0 < base r := by omega
  let _ : Nonempty (Fin ((base r)^4)) := ⟨⟨0, pow_pos hp _⟩⟩
  have hcard : n * (base r)^4 ≤ 2^(tau n+4*r) := by
    rw [pow_add, Nat.mul_comm 4, pow_mul]
    exact Nat.mul_le_mul (lt_pow_tau n).le le_rfl
  have hcut : cutoff m r * (base r)^7 ≤ 2*m := by
    have hm7 : (base r)^7 ≤ m :=
      (Nat.pow_le_pow_right hp (by decide : 7 ≤ 100)).trans (h.hsmall.trans h.hm)
    exact (div_upper m ((base r)^7)).trans (by omega)
  have hmass : 3*(tau n+4*r)*cutoff m r*(base r)^4 ≤ m := by
    have hrt := h.hr100
    have h1 : 6*(tau n+4*r) ≤ (base r)^3 := by
      have hf := Nat.pow_le_pow_left hb 2
      rw [pow_succ]
      have h2 := Nat.mul_le_mul_right (base r) hf
      omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = 6*(tau n+4*r) * (cutoff m r * (base r)^4) := by ring
      _ ≤ (base r)^3 * (cutoff m r * (base r)^4) := Nat.mul_le_mul_right _ h1
      _ = cutoff m r * (base r)^7 := by ring
      _ ≤ _ := hcut
  obtain ⟨bl, hbl, _⟩ := Balancing.balanced_cover_of_bits
    (S := Fin ((base r)^4)) A (cutoff m r) (tau n + 4*r)
    (Nat.succ_pos _) (by simpa using hcard) (by simpa only [hm, Fintype.card_fin] using hmass)
  refine ⟨bl, fun b y => ?_⟩
  change _ ≤ 2*m / (base r)^4
  have hh := hbl b y
  rw [hm, Fintype.card_fin] at hh
  exact hh

end
end Ramsey.Fixed
