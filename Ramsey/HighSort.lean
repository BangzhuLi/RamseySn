module

public import Mathlib.Data.Fintype.Card

@[expose] public section

/-! Enumerating one set of nodes for all thresholds, by nonincreasing weight. -/
namespace Ramsey.HighSort

open Finset
noncomputable section
variable {Y : Type} {s : ℕ}

theorem sorted [Fintype Y] (w : Y → ℕ) :
    ∃ ys : List Y, ys.Nodup ∧ (∀ y, y ∈ ys) ∧
      ys.Pairwise (fun y z => w y ≥ w z) := by
  let f (x y : Y) := decide (w x ≥ w y)
  let xs := (univ : Finset Y).toList
  refine ⟨xs.mergeSort f, (List.mergeSort_perm xs f).symm.nodup (nodup_toList _),
    fun y => List.mem_mergeSort.mpr (mem_toList.mpr (mem_univ _)), ?_⟩
  have tr : ∀ a b c, f a b = true → f b c = true → f a c = true := by
    simp only [f, decide_eq_true_eq]
    exact fun _ _ _ h k => le_trans k h
  have tot : ∀ a b, (f a b || f b a) = true := by
    simp only [f, Bool.or_eq_true, decide_eq_true_eq]
    exact fun a b => le_total (w b) (w a)
  simpa only [f, decide_eq_true_eq] using List.pairwise_mergeSort tr tot xs

def expand (s : ℕ) (ys : List Y) : List (Fin s × Y) :=
  ys.flatMap fun y => (univ : Finset (Fin s)).toList.map fun i => (i,y)

theorem mem_expand {y : Y} {i : Fin s} {ys : List Y} :
    (i,y) ∈ expand s ys ↔ y ∈ ys := by
  simp [expand]

theorem expand_pairwise {w : Y → ℕ} {ys : List Y} (s : ℕ)
    (h : ys.Pairwise (fun y z => w y ≥ w z)) :
    (expand s ys).Pairwise (fun a b => w a.2 ≥ w b.2) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact List.pairwise_of_forall (by simp)
  · refine h.imp ?_
    intro a b hab x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact hab

theorem expand_filter (s : ℕ) (ys : List Y) (p : Y → Bool) :
    ((expand s ys).filter fun a => p a.2) = expand s (ys.filter p) := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    unfold expand at *
    rw [List.flatMap_cons, List.filter_append, ih]
    by_cases h : p a = true
    · rw [List.filter_eq_self.mpr (by intro b hb; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb; exact h)]
      simp only [List.filter_cons_of_pos h, List.flatMap_cons]
    · rw [List.filter_eq_nil_iff.mpr (by intro b hb; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb; exact h)]
      simp only [List.filter_cons_of_neg h, List.nil_append]

theorem expand_map {U : Type} (s : ℕ) (ys : List Y) (f : Y → U) :
    expand s (ys.map f) = (expand s ys).map fun a => (a.1, f a.2) := by
  simp only [expand, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

end
end Ramsey.HighSort
