module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Kraft's inequality for binary records

A prefix-free code on a finite set is automatically injective. Counting its
extensions to any common depth yields a bound in natural numbers, then an
inequality for the sum of the associated dyadic weights.
-/

open Finset
namespace Ramsey.Kraft

variable {R : Type*} [Fintype R]

def words (n : ℕ) : Finset (List Bool) :=
  univ.image (fun f : Fin n → Bool => List.ofFn f)

private theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  unfold words
  rw [card_image_of_injective _ List.ofFn_injective]
  simp

private theorem mem_words {n : ℕ} {w : List Bool} :
    w ∈ words n ↔ w.length = n := by
  unfold words
  constructor
  · intro hw
    obtain ⟨f, _, rfl⟩ := mem_image.mp hw
    exact List.length_ofFn
  · rintro rfl
    exact mem_image.mpr ⟨w.get, mem_univ _, List.ofFn_get _⟩

/-- Count the disjoint extensions of codewords to depth `n`. -/
theorem extension_count (code : R → List Bool)
    (hc : ∀ a b, List.IsPrefix (code a) (code b) → a = b)
    (n : ℕ) (hn : ∀ b, (code b).length ≤ n) :
    (∑ b, 2 ^ (n - (code b).length) : ℕ) ≤ 2 ^ n := by
  let extensions (b : R) :=
    (words (n - (code b).length)).image fun w => code b ++ w
  have hsize (b : R) : (extensions b).card = 2 ^ (n - (code b).length) := by
    unfold extensions
    rw [card_image_of_injective _ (fun _ _ h => List.append_cancel_left h), card_words]
  have hprefix {b : R} {w : List Bool} (hw : w ∈ extensions b) :
      List.IsPrefix (code b) w := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hw
    exact List.prefix_append _ _
  have hdisj : (↑(univ : Finset R) : Set R).PairwiseDisjoint extensions := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro w ha hb
    rcases List.prefix_or_prefix_of_prefix (hprefix ha) (hprefix hb) with h | h
    · exact hab (hc a b h)
    · exact hab (hc b a h).symm
  have hs : univ.biUnion extensions ⊆ words n := by
    intro w hw
    obtain ⟨b, _, hbw⟩ := mem_biUnion.mp hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hbw
    rw [mem_words, List.length_append, mem_words.mp hu]
    exact Nat.add_sub_of_le (hn b)
  simpa only [card_biUnion hdisj, hsize, card_words] using card_le_card hs

/-- Finite Kraft inequality for prefix-free binary codewords. -/
theorem inequality (code : R → List Bool)
    (hc : ∀ a b, List.IsPrefix (code a) (code b) → a = b) :
    (∑ b : R, ((2 : ℝ) ^ (code b).length)⁻¹) ≤ 1 := by
  let n := univ.sup fun b => (code b).length
  have hn (b : R) : (code b).length ≤ n := le_sup (f := fun c => (code c).length) (mem_univ b)
  have ht : 0 < (2 : ℝ) := zero_lt_two
  have he := (Nat.cast_le (α := ℝ)).mpr (extension_count code hc n hn)
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at he
  apply (mul_le_mul_iff_right₀ (pow_pos ht n)).mp
  rw [mul_sum, mul_one]
  simpa only [fun b => pow_sub₀ (2 : ℝ) ht.ne' (hn b)] using he

end Ramsey.Kraft
