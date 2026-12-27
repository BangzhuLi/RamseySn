module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frequency arrays and threshold messages

Every permutation in the sample contributes once to each row and each
column of the frequency array. The low entries are summed within input
blocks. The resulting high and low threshold messages cover each output
letter exactly as many times as there are sample permutations.

The bounds below are finite identities and inequalities. The balancing
hypothesis for the low entries is explicit. Thresholds use zero-based
indices, so a letter of weight `w` is selected at indices `0, …, w - 1`.
-/

namespace Ramsey.Frequencies

open Finset

/-- Input letter and high threshold, or input block and low threshold. -/
abbrev Message (X S : Type*) (m r : ℕ) := (X × Fin m) ⊕ (S × Fin r)

variable {X S : Type*} [DecidableEq X] [DecidableEq S] [Fintype X] [Fintype S]
variable (A : Finset (Equiv.Perm X)) (block : X → S) (u₀ : ℕ)

/-- Number of permutations sending the input `x` to the output `y`. -/
def weight (x y : X) : ℕ := #{g ∈ A | g x = y}

theorem row_sum (x : X) : ∑ y, weight A x y = A.card := by
  simpa [weight] using sum_card_fiberwise_eq_card_filter A univ (fun g ↦ g x)

theorem column_sum (y : X) : ∑ x, weight A x y = A.card := by
  have heq : ∀ x, weight A x y = #{g ∈ A | g.symm y = x} := by
    intro x
    unfold weight
    apply congrArg Finset.card
    ext g
    simp only [mem_filter]
    exact and_congr_right fun _ ↦ g.eq_symm_apply.symm.trans eq_comm
  simp_rw [heq]
  simpa using sum_card_fiberwise_eq_card_filter A univ (fun g ↦ g.symm y)

/-- High entries retain their weights. -/
def high (x y : X) : ℕ := if u₀ ≤ weight A x y then weight A x y else 0

/-- Light entries are collected in the block containing their input. -/
def low (b : S) (y : X) : ℕ :=
  ∑ x with block x = b, if u₀ ≤ weight A x y then 0 else weight A x y

omit [Fintype X] in
theorem high_le (x y : X) : high A u₀ x y ≤ A.card := by
  unfold high
  split
  · exact card_filter_le _ _
  · exact Nat.zero_le _

theorem column_balance (y : X) :
    (∑ x, high A u₀ x y) + (∑ b, low A block u₀ b y) = A.card := by
  unfold low
  rw [sum_fiberwise, ← sum_add_distrib, ← column_sum A y]
  apply sum_congr rfl
  intro x _
  unfold high
  split <;> simp

/-- The threshold messages as actual finite subsets of output letters. -/
def selected (r : ℕ) : Message X S A.card r → Finset X
  | .inl (x, u) => {y | u.val < high A u₀ x y}
  | .inr (b, u) => {y | u.val < low A block u₀ b y}

/-- A threshold family contributes the minimum of its length and the weight. -/
theorem threshold_count (r w : ℕ) :
    (∑ i : Fin r, if i.val < w then 1 else 0) = min r w := by
  have h : (range r).filter (fun i ↦ i < w) = range (min r w) := by
    ext i
    simp only [mem_filter, mem_range, lt_min_iff]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < w then 1 else 0) r,
      ← card_filter (fun i ↦ i < w) (range r), h, card_range]

/-- Exact pointwise multiplicity for the adaptive cover. The only
balancing requirement is that each light block weight fits in `r` slots. -/
theorem exact_cover (r : ℕ) (hbal : ∀ b y, low A block u₀ b y ≤ r) (y : X) :
    #{a | y ∈ selected A block u₀ r a} = A.card := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [selected, mem_filter, mem_univ, true_and, threshold_count]
  simp_rw [fun x ↦ min_eq_right (high_le A u₀ x y), fun b ↦ min_eq_right (hbal b y)]
  exact column_balance A block u₀ y

/-- Total number of nonempty coordinate *occurrences*, with multiplicity. -/
theorem total_occurrences (r : ℕ) (hbal : ∀ b y, low A block u₀ b y ≤ r) :
    (∑ a, (selected A block u₀ r a).card) = Fintype.card X * A.card := by
  have hsel : ∀ a, (selected A block u₀ r a).card = #{y | y ∈ selected A block u₀ r a} :=
    fun a ↦ by simp
  simp_rw [hsel, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, exact_cover A block u₀ r hbal]
  simp

omit [DecidableEq X] [DecidableEq S] in
/-- Empty messages also count towards the fixed-length header budget. -/
theorem message_count (m r : ℕ) (h : Fintype.card S * r ≤ 2 * m) :
    Fintype.card (Message X S m r) ≤ (Fintype.card X + 2) * m := by
  simp only [Message, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]
  exact Nat.add_le_add_left h _

omit [Fintype S] in
/-- For a block, entries below the direct-write cutoff can occur at most
once per output letter per unit of the cutoff, over *all* its thresholds. -/
theorem block_tail (b : S) (r U : ℕ) :
    (∑ i : Fin r, #{y | i.val < low A block u₀ b y ∧ low A block u₀ b y < U}) ≤
      Fintype.card X * U := by
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _y : X, ∑ i : Fin r, if i.val < U then 1 else 0 := by
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro i _
      split
      · next h => simp [lt_trans h.1 h.2]
      · exact Nat.zero_le _
    _ ≤ _ := by
      simp only [threshold_count]
      simpa using Nat.mul_le_mul_left (Fintype.card X) (min_le_right r U)

/-- The direct small-weight tail costs at most `q n U s ν` bits, counting
`s` images per output letter and `ν` bits per image. -/
theorem tail_cost (r U s ν : ℕ) :
    (∑ b, ∑ i : Fin r,
        #{y | y ∈ selected A block u₀ r (.inr (b, i)) ∧ low A block u₀ b y < U} * s * ν) ≤
      Fintype.card S * Fintype.card X * U * s * ν := by
  simp only [selected, mem_filter, mem_univ, true_and]
  calc
    _ ≤ ∑ _b : S, Fintype.card X * U * s * ν := by
      apply sum_le_sum
      intro b _
      rw [← sum_mul, ← sum_mul]
      exact Nat.mul_le_mul_right ν (Nat.mul_le_mul_right s (block_tail A block u₀ b r U))
    _ = _ := by simp [mul_assoc]

omit [DecidableEq X] in
/-- The total cost of sending all forward images on the input blocks for
each low threshold is exact. The blocks need not be nonempty or balanced. -/
theorem block_image_cost (r s ν : ℕ) :
    (∑ b, ∑ _i : Fin r, #{x | block x = b} * s * ν) = Fintype.card X * r * s * ν := by
  rw [sum_comm]
  simp [← sum_mul, sum_card_fiberwise_eq_card_filter]
  ring

/-- A graph list for a high-frequency band of scale `h` can be requested
only in the first `2h` threshold slots. -/
theorem band_slots (x : X) (h : ℕ) :
    #{i : Fin A.card | ∃ y, i.val < high A u₀ x y ∧
        h ≤ high A u₀ x y ∧ high A u₀ x y < 2 * h} ≤ 2 * h := by
  rw [card_filter]
  refine le_trans ?_ ((threshold_count A.card (2 * h)).le.trans (min_le_right _ _))
  apply sum_le_sum
  intro i _
  split
  · next hp =>
      obtain ⟨y, hi, _, hy⟩ := hp
      simp [lt_trans hi hy]
  · exact Nat.zero_le _

/-- If the bit charge of a graph list at scale `h` is at most `Z / h`,
the sum of its charges over all input letters, thresholds and bands is
at most `2 n |H| Z`. We count a band once per nonempty occurrence even
if many output letters in that message use the same graph. -/
theorem graph_cost (H : Finset ℕ) (charge : ℕ → ℕ) (Z : ℕ)
    (hz : ∀ h ∈ H, h * charge h ≤ Z) :
    (∑ x, ∑ i : Fin A.card, ∑ h ∈ H,
      if (∃ y, i.val < high A u₀ x y ∧ h ≤ high A u₀ x y ∧ high A u₀ x y < 2 * h)
      then charge h else 0) ≤ 2 * Fintype.card X * H.card * Z := by
  calc
    _ ≤ ∑ _x : X, ∑ _h ∈ H, 2 * Z := by
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      apply sum_le_sum
      intro h hh
      rw [← sum_filter, sum_const]
      calc
        _ ≤ 2 * h * charge h := by
          simpa using Nat.mul_le_mul_right (charge h) (band_slots A u₀ x h)
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (hz h hh)
    _ = _ := by simp; ring


/-- The number of high-frequency fibers in a row above a given scale
is at most the row mass divided by that scale, written without division. -/
theorem row_scale (x : X) (h : ℕ) :
    #{y | h ≤ high A u₀ x y} * h ≤ A.card := by
  have hsum : ∑ y, (if h ≤ high A u₀ x y then h else 0) ≤ ∑ y, weight A x y := by
    apply sum_le_sum
    intro y _
    split
    · next hy =>
      have hle : high A u₀ x y ≤ weight A x y := by unfold high; split <;> simp
      exact hy.trans hle
    · exact Nat.zero_le _
  rw [row_sum, ← sum_filter] at hsum
  simpa using hsum

/-- A seed is sent once for each high output letter in each threshold
message. Each input row therefore uses at most `m` seeds. -/
theorem seeds_per_row (x : X) :
    (∑ i : Fin A.card, #{y | i.val < high A u₀ x y}) ≤ A.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  simp only [threshold_count]
  simp_rw [fun y ↦ min_eq_right (high_le A u₀ x y)]
  rw [← row_sum A x]
  apply sum_le_sum
  intro y _
  unfold high
  split <;> simp

end Ramsey.Frequencies
