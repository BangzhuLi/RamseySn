module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Adaptive projection bounds by finite prefix counts

For a finite source of words, the cost of a letter is the reciprocal conditional
probability of its observed value given the preceding letters. All costs are at
least one and, when the words identify the source, their product is the size of
the source. The main inequality `fiber_bound` bounds the sum of products of
selected costs on any set of words that agree on the selected coordinates.

No independence of the letters is assumed. The coordinates can be chosen
separately for each record of a code, provided that a record determines both
the selection and the values on the selection.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ramsey.Adaptive
variable {Ω V : Type*} [Fintype Ω]

/-- The first `i` symbols of the word of `x`. -/
def initial (v : Ω → ℕ → V) (i : ℕ) (x : Ω) : Fin i → V :=
  fun k => v x k.val

/-- The samples sharing an initial segment with `x`. -/
def cell (v : Ω → ℕ → V) (i : ℕ) (x : Ω) : Finset Ω :=
  univ.filter fun y => initial v i y = initial v i x

private theorem mem_cell {v : Ω → ℕ → V} {i : ℕ} {x y : Ω} :
    y ∈ cell v i x ↔ ∀ k < i, v y k = v x k := by
  simp only [cell, mem_filter, mem_univ, true_and]
  constructor
  · intro h k hk
    exact congrFun h ⟨k, hk⟩
  · intro h
    exact funext fun k => h k.val k.isLt

private theorem cell_nonempty (v : Ω → ℕ → V) (i : ℕ) (x : Ω) :
    (cell v i x).Nonempty :=
  ⟨x, mem_cell.mpr fun _ _ => rfl⟩

private theorem cell_pos (v : Ω → ℕ → V) (i : ℕ) (x : Ω) :
    0 < ((cell v i x).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (cell_nonempty v i x))

private theorem cell_subset {v : Ω → ℕ → V} {i j : ℕ} {x y : Ω}
    (hy : y ∈ cell v i x) (hij : i ≤ j) : cell v j y ⊆ cell v i x := by
  intro z hz
  exact mem_cell.mpr fun k hk =>
    (mem_cell.mp hz k (lt_of_lt_of_le hk hij)).trans (mem_cell.mp hy k hk)

private theorem cell_eq {v : Ω → ℕ → V} {i : ℕ} {x y : Ω}
    (hy : y ∈ cell v i x) : cell v i y = cell v i x := by
  have heq := (mem_filter.mp hy).2
  unfold cell
  rw [heq]

/-- Reciprocals of the successive conditional probabilities for a uniform source. -/
def cost (v : Ω → ℕ → V) (x : Ω) (i : ℕ) : ℝ :=
  (cell v i x).card / ((cell v (i + 1) x).card : ℝ)

theorem one_le_cost (v : Ω → ℕ → V) (x : Ω) (i : ℕ) : 1 ≤ cost v x i := by
  apply (one_le_div (cell_pos v (i + 1) x)).mpr
  exact Nat.cast_le.mpr (card_le_card
    (cell_subset (mem_cell.mpr fun _ _ => rfl) (Nat.le_succ i)))

private theorem prod_cost_cell (v : Ω → ℕ → V) (d : ℕ) (x : Ω) :
    (∏ i ∈ range d, cost v x i) * ((cell v d x).card : ℝ) = Fintype.card Ω := by
  induction d with
  | zero =>
    have hzero : cell v 0 x = univ := by ext y; simp [mem_cell]
    simp [hzero]
  | succ d ih =>
    rw [prod_range_succ, mul_assoc]
    have h : cost v x d * ((cell v (d + 1) x).card : ℝ) = (cell v d x).card :=
      div_mul_cancel₀ _ (cell_pos v (d + 1) x).ne'
    rw [h, ih]

/-- If the words distinguish the samples, the costs telescope to the sample count. -/
theorem prod_cost (v : Ω → ℕ → V) {d : ℕ}
    (hv : ∀ x y, (∀ i < d, v x i = v y i) → x = y) (x : Ω) :
    ∏ i ∈ range d, cost v x i = Fintype.card Ω := by
  have h : cell v d x = {x} := by
    ext y
    rw [mem_cell, mem_singleton]
    exact ⟨hv y x, fun hy _ _ => by rw [hy]⟩
  simpa [h] using prod_cost_cell v d x

omit [Fintype Ω] in
/-- Weighted sums with a common fingerprint can be compared fingerprint by
fingerprint. This also allows empty fibers on the left. -/
private theorem sum_le_card_by_fibers {K : Type*} [DecidableEq K] (g : Ω → K)
    {f s : Finset Ω} (hfs : f ⊆ s) (w : Ω → ℝ)
    (h : ∀ k : K, (∑ x ∈ f with g x = k, w x) ≤
      ((s.filter fun x => g x = k).card : ℝ)) :
    ∑ x ∈ f, w x ≤ (s.card : ℝ) := by
  have hf : ∀ x ∈ f, g x ∈ s.image g := fun x hx => mem_image_of_mem g (hfs hx)
  have hs : ∀ x ∈ s, g x ∈ s.image g := fun x hx => mem_image_of_mem g hx
  calc
    ∑ x ∈ f, w x = ∑ k ∈ s.image g, ∑ x ∈ f with g x = k, w x :=
      (sum_fiberwise_of_maps_to hf w).symm
    _ ≤ ∑ k ∈ s.image g, ∑ x ∈ s with g x = k, (1 : ℝ) := by
      apply sum_le_sum
      intro k _
      simpa using h k
    _ = ∑ _ ∈ s, (1 : ℝ) := sum_fiberwise_of_maps_to hs _
    _ = (s.card : ℝ) := by simp

/-- An ambient set need only contain the relevant initial-segment classes.
Inside each class for the first selected coordinate, all surviving samples
belong to the same child class. The cost ratio pays for passing to that child. -/
private theorem fiber_bound_aux (v : Ω → ℕ → V) (T : Finset ℕ)
    (f s : Finset Ω) (hfs : f ⊆ s)
    (h : ∀ x ∈ f, ∀ y ∈ f, ∀ i ∈ T, v x i = v y i)
    (hs : ∀ x ∈ f, ∀ i ∈ T, cell v i x ⊆ s) :
    (∑ x ∈ f, ∏ i ∈ T, cost v x i) ≤ (s.card : ℝ) := by
  induction T using Finset.induction_on_min generalizing f s with
  | empty =>
    simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_card hfs)
  | insert i T hi ih =>
    have hiT : i ∉ T := fun hi' => (lt_irrefl i) (hi i hi')
    apply sum_le_card_by_fibers (initial v i) hfs
    intro k
    let b := f.filter fun y => initial v i y = k
    by_cases hb : b.Nonempty
    · obtain ⟨x, hx⟩ := hb
      obtain ⟨hxf, hxk⟩ := mem_filter.mp hx
      have hsc : (s.filter fun y => initial v i y = k) = cell v i x := by
        ext y
        rw [mem_filter]
        have hiff : (initial v i y = k) ↔ y ∈ cell v i x := by
          simp [cell, hxk]
        rw [hiff]
        exact ⟨And.right, fun hy => ⟨hs x hxf i (mem_insert_self _ _) hy, hy⟩⟩
      have hbf : b ⊆ f := filter_subset _ _
      have hib (y : Ω) (hy : y ∈ b) : y ∈ cell v i x := by
        exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hy).2).trans hxk.symm⟩
      have hbc : b ⊆ cell v (i + 1) x := by
        intro y hy
        apply mem_cell.mpr
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji | rfl
        · exact mem_cell.mp (hib y hy) j hji
        · exact h y (hbf hy) x hxf _ (mem_insert_self _ _)
      have hsmall := ih b (cell v (i + 1) x) hbc
        (fun y hy z hz j hj => h y (hbf hy) z (hbf hz) j (mem_insert_of_mem hj))
        (fun y hy j hj => cell_subset (hbc hy) (hi j hj))
      rw [hsc]
      calc
        (∑ y ∈ b, ∏ j ∈ insert i T, cost v y j) =
            cost v x i * (∑ y ∈ b, ∏ j ∈ T, cost v y j) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro y hy
          rw [prod_insert hiT]
          have heq : cost v y i = cost v x i := by
            unfold cost
            rw [cell_eq (hib y hy), cell_eq (hbc hy)]
          rw [heq]
        _ ≤ cost v x i * ((cell v (i + 1) x).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans (one_le_cost v x i))
        _ = ((cell v i x).card : ℝ) := div_mul_cancel₀ _ (cell_pos v (i + 1) x).ne'
    · rw [show f.filter (fun y => initial v i y = k) = ∅ from
            not_nonempty_iff_eq_empty.mp hb, sum_empty]
      exact Nat.cast_nonneg _

/-- A fiber of a record revealing the selected symbols satisfies the
multiplicative adaptive projection inequality. The set `T` can vary between
records, and the fiber may be any subset of the corresponding cylinder. -/
theorem fiber_bound (v : Ω → ℕ → V) (f : Finset Ω) (T : Finset ℕ)
    (h : ∀ x ∈ f, ∀ y ∈ f, ∀ i ∈ T, v x i = v y i) :
    (∑ x ∈ f, ∏ i ∈ T, cost v x i) ≤ Fintype.card Ω := by
  rw [← card_univ]
  exact fiber_bound_aux v T f univ (subset_univ _) h (fun _ _ _ _ => subset_univ _)

end Ramsey.Adaptive
