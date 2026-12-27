module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite bit budget

The unit of length is one bit. Here `u/m` is the sampling rate, `d` is the
sample size, `r` bounds log₂ B from above, `q` is the number of input blocks,
`z` is the number of thresholds per input block and `ν` is the image width.
The scale `ℓ` is an integer upper approximation to log₂(n!).

The lemmas combine finite inequalities. The choice of asymptotic parameters
and the construction of the actual binary records are separate tasks.
-/

namespace Ramsey.Budget

set_option autoImplicit false

/-- A single band costs at most this many bits divided by its scale.
The extra m pays for the list length field even for an empty list. -/
def graphUnit (j m r : ℕ) : ℕ :=
  (41 * j * m * (8 * r + 1) * r + m) * (32 * r)

/-- Turn the list-length estimate of `Merging.band_merging` into the input
for `Frequencies.graph_cost`. There is one field for each label and one
field for the list length. -/
theorem band_charge (j m r h len : ℕ) (hm : h ≤ m)
    (hlen : 2 * h * len ≤ 82 * j * m * (8 * r + 1) * r) :
    h * ((len + 1) * (32 * r)) ≤ graphUnit j m r := by
  have hhalf : h * len ≤ 41 * j * m * (8 * r + 1) * r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [← Nat.mul_assoc]
    exact hlen.trans_eq (by ring)
  unfold graphUnit
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add hhalf hm)

/-- The sample numbers fit into the proposed field width. -/
theorem sample_width (j d B r : ℕ) (hj : j ≤ B) (hr : 1 ≤ r)
    (hB : B ≤ 2 ^ r) (hd : d ≤ 10 * j * B ^ 12) : d < 2 ^ (32 * r) := by
  calc
    d ≤ 10 * j * B ^ 12 := hd
    _ ≤ 10 * (2 ^ r) * (2 ^ r) ^ 12 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hj.trans hB)) (Nat.pow_le_pow_left hB _)
    _ < 2 ^ 4 * (2 ^ r) * (2 ^ r) ^ 12 := by
      have hp : 0 < (2 : ℕ) ^ r := Nat.pow_pos (by decide)
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (by decide) hp) (Nat.pow_pos hp)
    _ = 2 ^ (4 + r + r * 12) := by rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (32 * r) := Nat.pow_le_pow_right (by decide) (by omega)

/-- List lengths also fit into a 32r-bit field, uniformly in the scale h. -/
theorem length_width (j m r h len B : ℕ) (hj : j ≤ B) (hr : 1 ≤ r)
    (hB : B ≤ 2 ^ r) (hh : 0 < h) (hm : m ≤ h * B ^ 7)
    (hlen : 2 * h * len ≤ 82 * j * m * (8 * r + 1) * r) :
    len < 2 ^ (32 * r) := by
  have hlen' : len ≤ 41 * j * B ^ 7 * (8 * r + 1) * r := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) hh)
    calc
      _ ≤ 82 * j * m * (8 * r + 1) * r := hlen
      _ ≤ 82 * j * (h * B ^ 7) * (8 * r + 1) * r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
      _ = _ := by ring
  have hr' : r ≤ 2 ^ r := (Nat.lt_two_pow_self).le
  have hp : 0 < (2 : ℕ) ^ r := Nat.pow_pos (by decide)
  calc
    len ≤ 41 * j * B ^ 7 * (8 * r + 1) * r := hlen'
    _ ≤ 41 * (2 ^ r) * (2 ^ r) ^ 7 * (9 * (2 ^ r)) * (2 ^ r) :=
      Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hj.trans hB))
          (Nat.pow_le_pow_left hB _)) (by omega)) hr'
    _ = 369 * (2 ^ r) ^ 10 := by ring
    _ < 2 ^ 9 * (2 ^ r) ^ 10 := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos hp)
    _ = 2 ^ (9 + r * 10) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (32 * r) := Nat.pow_le_pow_right (by decide) (by omega)

/-- The quartic logarithm comes from the two merging factors, the field
width, and the number of dyadic bands. -/
theorem graph_cost (n j m r bands τ : ℕ) (hj : 1 ≤ j) (hr : 1 ≤ r)
    (hb : bands ≤ 8 * r) (ht : r ^ 4 ≤ τ) :
    2 * n * bands * graphUnit j m r ≤ 189440 * (n * j * m * τ) := by
  have hm : m ≤ j * m * r * r := by
    exact (Nat.le_mul_of_pos_left m hj).trans
      ((Nat.le_mul_of_pos_right _ hr).trans (Nat.le_mul_of_pos_right _ hr))
  have hu : 41 * j * m * (8 * r + 1) * r + m ≤ 370 * j * m * r * r := by
    calc
      _ ≤ 41 * j * m * (9 * r) * r + j * m * r * r :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) hm
      _ = _ := by ring
  calc
    _ ≤ 2 * n * (8 * r) * (370 * j * m * r * r * (32 * r)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_right _ hu)
    _ = 189440 * (n * j * m * r ^ 4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)


/-- The seven disjoint portions of the total length of all local messages
for a single sample, with each threshold message charged independently. -/
structure Charges where
  header : ℕ
  graphs : ℕ
  seeds : ℕ
  freshHigh : ℕ
  freshLow : ℕ
  images : ℕ
  tail : ℕ

def Charges.total (c : Charges) : ℕ :=
  c.header + c.graphs + c.seeds + c.freshHigh + c.freshLow + c.images + c.tail

/-- Parameters that may vary from sample to sample, even within a fixed
tuple-counting problem. -/
structure Parameters where
  r : ℕ
  bands : ℕ
  τ : ℕ
  ν : ℕ
  q : ℕ
  z : ℕ
  s : ℕ
  U : ℕ
  d : ℕ
  u : ℕ

/-- Finite slack inequalities. These do not involve a Ramsey constant. -/
structure Slack (p : Parameters) (n j m ℓ : ℕ) : Prop where
  hn : 1 ≤ n
  hj : 1 ≤ j
  hr : 1 ≤ p.r
  hu : 0 < p.u
  hb : p.bands ≤ 8 * p.r
  ht : p.r ^ 4 ≤ p.τ
  hv : p.ν ≤ p.τ
  hd : p.d ≤ 10 * j * p.u
  hs : p.s ≤ p.q
  hz : p.z * p.q ≤ 2 * m
  htail : p.q * p.s * p.U ≤ m
  hl : n * p.τ ≤ 8 * ℓ

/-- Sufficient field-by-field charges. Each header gives the size in τ bits
and each selected entry pays τ bits for a letter and 4τ for its weight.
The two fresh-key inequalities have denominators cleared. -/
structure Within (c : Charges) (p : Parameters) (n j m : ℕ) : Prop where
  header : c.header ≤ (n + 2) * m * p.τ + n * m * (p.τ + 4 * p.τ)
  graphs : c.graphs ≤ 2 * n * p.bands * graphUnit j m p.r
  seeds : c.seeds ≤ n * m * (32 * p.r)
  freshHigh : p.u * c.freshHigh ≤ 4 * n * p.d * p.ν * m
  freshLow : p.u * c.freshLow ≤ 2 * n * p.d * p.ν * m
  images : c.images ≤ n * p.z * p.s * p.ν
  tail : c.tail ≤ p.q * n * p.U * p.s * p.ν

/-- The factors 4 and 2 from the high- and low-key rules both cancel the
sampling rate, leaving no dependence on the number of centres. -/
theorem fresh_cost (p : Parameters) (n j m ℓ a t : ℕ) (hp : Slack p n j m ℓ)
    (h : p.u * a ≤ t * n * p.d * p.ν * m) :
    a ≤ 10 * t * (n * j * m * p.τ) := by
  apply Nat.le_of_mul_le_mul_left _ hp.hu
  calc
    p.u * a ≤ t * n * p.d * p.ν * m := h
    _ ≤ t * n * (10 * j * p.u) * p.τ * m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp.hd) hp.hv)
    _ = _ := by ring

/-- The same constant works for every choice of parameters satisfying the
displayed finite inequalities. In particular it is independent of m/L. -/
theorem local_cost {p : Parameters} {n j m ℓ : ℕ} {c : Charges}
    (hp : Slack p n j m ℓ) (hc : Within c p n j m) :
    c.total ≤ 1516344 * j * ℓ * m := by
  let W := n * j * m * p.τ
  have small : n * m * p.τ ≤ W :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right n hp.hj))
  have hhead : c.header ≤ 8 * W := by
    have hn := hp.hn
    calc
      _ ≤ (n + 2) * m * p.τ + n * m * (p.τ + 4 * p.τ) := hc.header
      _ ≤ (3 * n) * m * p.τ + n * m * (p.τ + 4 * p.τ) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) _
      _ = 8 * (n * m * p.τ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have hgraph : c.graphs ≤ 189440 * W :=
    hc.graphs.trans (graph_cost _ _ _ _ _ _ hp.hj hp.hr hp.hb hp.ht)
  have hseed : c.seeds ≤ 32 * W := by
    have hr : p.r ≤ p.τ := by
      have he : p.r ^ 1 ≤ p.r ^ 4 := Nat.pow_le_pow_right hp.hr (by decide)
      rw [pow_one] at he
      exact he.trans hp.ht
    calc
      _ ≤ n * m * (32 * p.r) := hc.seeds
      _ ≤ n * m * (32 * p.τ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
      _ = 32 * (n * m * p.τ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have hhi : c.freshHigh ≤ 40 * W := fresh_cost p n j m ℓ _ 4 hp hc.freshHigh
  have hlo : c.freshLow ≤ 20 * W := fresh_cost p n j m ℓ _ 2 hp hc.freshLow
  have him : c.images ≤ 2 * W := by
    have hz := (Nat.mul_le_mul_left p.z hp.hs).trans hp.hz
    calc
      _ ≤ n * p.z * p.s * p.ν := hc.images
      _ = n * (p.z * p.s) * p.ν := by ring
      _ ≤ n * (2 * m) * p.τ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hz) hp.hv
      _ = 2 * (n * m * p.τ) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have htail : c.tail ≤ W := by
    calc
      _ ≤ p.q * n * p.U * p.s * p.ν := hc.tail
      _ = n * (p.q * p.s * p.U) * p.ν := by ring
      _ ≤ n * m * p.τ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp.htail) hp.hv
      _ ≤ _ := small
  calc
    c.total ≤ 189543 * W := by unfold Charges.total; omega
    _ = 189543 * j * m * (n * p.τ) := by unfold W; ring
    _ ≤ 189543 * j * m * (8 * ℓ) := Nat.mul_le_mul_left _ hp.hl
    _ = _ := by ring

/-- Include the length of a common public record, paid once after division
by m. Its contribution is multiplied by m in this undivided inequality. -/
theorem total_cost {p : Parameters} {n j m ℓ shared : ℕ} {c : Charges}
    (hp : Slack p n j m ℓ) (hc : Within c p n j m) (hpub : shared ≤ ℓ) :
    m * shared + c.total ≤ 1600000 * j * ℓ * m := by
  have hs : m * shared ≤ j * ℓ * m := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (hpub.trans (Nat.le_mul_of_pos_left _ hp.hj))
  calc
    _ ≤ j * ℓ * m + 1516344 * j * ℓ * m := Nat.add_le_add hs (local_cost hp hc)
    _ = 1516345 * (j * ℓ * m) := by ring
    _ ≤ 1600000 * (j * ℓ * m) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring


/-- The dyadic bands above the cutoff have at most 8r scales. -/
theorem band_count (H : Finset ℕ) (m B r h₀ : ℕ) (hr : 1 ≤ r) (hB : B ≤ 2 ^ r)
    (hh : 0 < h₀) (hm : m ≤ h₀ * B ^ 7)
    (hH : ∀ h ∈ H, h ≤ m ∧ ∃ a : ℕ, h = h₀ * 2 ^ a) :
    H.card ≤ 8 * r := by
  have sub : H ⊆ (Finset.range (8 * r)).image (fun a => h₀ * 2 ^ a) := by
    intro h hmem
    obtain ⟨hle, a, rfl⟩ := hH h hmem
    have he : 2 ^ a ≤ (2 : ℕ) ^ (r * 7) := by
      rw [pow_mul]
      exact (Nat.le_of_mul_le_mul_left (hle.trans hm) hh).trans (Nat.pow_le_pow_left hB 7)
    have ha : a ≤ r * 7 := by
      by_contra! hn
      exact Nat.not_lt_of_ge he (Nat.pow_lt_pow_right (by decide) hn)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- In the sparse sampling regime the rounded cutoff U automatically
satisfies the tail condition. The last hypothesis allows one extra unit
for rounding 100τm/B^12 upwards. -/
theorem tail_slack (m B τ q s U : ℕ) (hB : 3 ≤ B) (ht : τ ≤ B)
    (hq : q ≤ B ^ 4) (hs : s ≤ B) (hm : B ^ 12 ≤ m)
    (hu : U * B ^ 12 ≤ 100 * τ * m + B ^ 12) :
    q * s * U ≤ m := by
  have hp : 0 < B := by omega
  have hr : 101 ≤ B ^ 6 := (by decide : 101 ≤ (3 : ℕ) ^ 6).trans (Nat.pow_le_pow_left hB _)
  have he : U * B ^ 12 ≤ 101 * B * m := by
    calc
      _ ≤ 100 * τ * m + B ^ 12 := hu
      _ ≤ 100 * B * m + B * m := Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
        (hm.trans (Nat.le_mul_of_pos_left _ hp))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B ^ 12 from Nat.pow_pos hp)
  calc
    q * s * U * B ^ 12 = q * s * (U * B ^ 12) := by ring
    _ ≤ B ^ 4 * B * (101 * B * m) := Nat.mul_le_mul (Nat.mul_le_mul hq hs) he
    _ = 101 * (B ^ 6 * m) := by ring
    _ ≤ B ^ 6 * (B ^ 6 * m) := Nat.mul_le_mul_right _ hr
    _ = _ := by ring

end Ramsey.Budget
