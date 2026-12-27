module

public import Ramsey.Decoder

@[expose] public section

/-!
# Fixed-width records and bounded lists

A count field followed by fixed-width items is self-delimiting. The width
of an item may be zero when its alphabet contains at most one element.
-/

namespace Ramsey.LowCode
open Ramsey.Decoder
open scoped Classical

variable {α : Type} [Fintype α]

theorem fixed_code (w : ℕ) (ha : Fintype.card α ≤ 2^w) :
    ∃ enc : α → List Bool, (∀ x, (enc x).length = w) ∧
      ∀ x y, List.IsPrefix (enc x) (enc y) → x=y := by
  obtain ⟨pack⟩ := fields_exist ha
  refine ⟨fun x => List.ofFn (pack x), fun x => List.length_ofFn, ?_⟩
  intro x y hp
  apply pack.injective
  apply List.ofFn_injective
  exact hp.eq_of_length (by simp)

theorem append_prefix {A B : Type} {enc : A → List B}
    (he : ∀ x y, List.IsPrefix (enc x) (enc y) → x=y)
    {x y : A} {l r : List B}
    (hp : List.IsPrefix (enc x ++ l) (enc y ++ r)) :
    x = y ∧ List.IsPrefix l r := by
  have e : x = y := by
    rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hp)
        (List.prefix_append _ _) with h | h
    · exact he x y h
    · exact (he y x h).symm
  subst y
  rw [List.prefix_append_right_inj] at hp
  exact ⟨rfl, hp⟩

private theorem payload {A : Type} {enc : A → List Bool}
    (he : ∀ x y, List.IsPrefix (enc x) (enc y) → x=y)
    (a b : List A) (hl : a.length=b.length)
    (hp : List.IsPrefix (a.flatMap enc) (b.flatMap enc)) : a=b := by
  induction a generalizing b with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      rw [List.flatMap_cons, List.flatMap_cons] at hp
      obtain ⟨h,e⟩ := append_prefix he hp
      exact congr (congrArg List.cons h) (ih ys (Nat.succ.inj hl) e)

theorem list_code (n τ w : ℕ) (hn : n+1 ≤ 2^τ) (ha : Fintype.card α ≤ 2^w) :
    ∃ enc : List α → List Bool,
      (∀ a, a.length ≤ n → (enc a).length = τ + w*a.length) ∧
      ∀ a b, a.length ≤ n → b.length ≤ n →
        List.IsPrefix (enc a) (enc b) → a=b := by
  obtain ⟨num, hnlen, hnum⟩ := fixed_code (α := Fin (n+1)) τ (by simpa using hn)
  obtain ⟨item, hlen, hitem⟩ := fixed_code w ha
  let size (a : List α) : Fin (n+1) := ⟨min a.length n, by omega⟩
  refine ⟨fun a => num (size a) ++ a.flatMap item, ?_, ?_⟩
  · intro a ha₀
    clear ha₀
    rw [List.length_append, hnlen]
    congr 1
    induction a with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, hlen, List.length_cons,
        ih, Nat.mul_succ, Nat.add_comm]
  · intro a b h₁ h₂ hp
    obtain ⟨he, hc⟩ := append_prefix hnum hp
    apply payload hitem a b _ hc
    simpa only [size, min_eq_left h₁, min_eq_left h₂] using congrArg Fin.val he

end Ramsey.LowCode
