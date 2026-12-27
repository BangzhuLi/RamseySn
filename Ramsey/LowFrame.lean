module

public import Ramsey.LowCode
public import Ramsey.Common

@[expose] public section

/-!
# Low-channel header

Record the images of a whole block once, then the selected output letters in
their visit order. A single marker per letter distinguishes a literal from
a letter sent through the first-use algorithm.
-/

namespace Ramsey.LowSide
open Finset Ramsey.Transfer Ramsey.LowCode Ramsey.Common Ramsey.Budget
open scoped Classical
noncomputable section

variable {n s m j B cutoff : ℕ} {p : Parameters} {S : Finset (Fin n)}

structure Frame (s : ℕ) (S : Finset (Fin n)) where
  small : List (Fin n)
  large : List (Fin n)
  picture : Fin s → ↥S → Fin n

namespace Frame

def tagged (f : Frame s S) : List (Fin n × Bool) :=
  f.small.map (fun y => (y, false)) ++ f.large.map (fun y => (y, true))

theorem tagged_injective {f g : Frame s S} (ht : f.tagged = g.tagged)
    (hp : f.picture = g.picture) : f = g := by
  have hs (xs : Frame s S) :
      xs.tagged.filterMap (fun t => if t.2 then none else some t.1) = xs.small := by
    simp [tagged, List.filterMap_map]
  have hl (xs : Frame s S) :
      xs.tagged.filterMap (fun t => if t.2 then some t.1 else none) = xs.large := by
    simp [tagged, List.filterMap_map]
  have e₁ : f.small = g.small := by rw [← hs f, ht, hs]
  have e₂ : f.large = g.large := by rw [← hl f, ht, hl]
  cases f
  cases g
  congr

def images (f : Frame s S) (i : Fin s) (z : Fin n) : Fin n :=
  if hz : z ∈ S then f.picture i ⟨z, hz⟩ else z

theorem header_exists (cfg : Good p n m j B cutoff) (S : Finset (Fin n)) :
    ∃ enc : Frame p.s S → List Bool,
      (∀ f, f.tagged.length ≤ n →
        (enc f).length =
          p.τ + f.tagged.length * (p.τ + 4*p.τ) + S.card * p.s * p.ν) ∧
      ∀ f g, f.tagged.length ≤ n → g.tagged.length ≤ n →
        List.IsPrefix (enc f) (enc g) → f = g := by
  have hpair : Fintype.card (Fin n × Bool) ≤ 2^(p.τ + 4*p.τ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_add]
    refine Nat.mul_le_mul cfg.size.le ?_
    have ht := cfg.tlarge
    exact le_trans (show 2 ≤ 2^1 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hpic :
      Fintype.card (Fin p.s → ↥S → Fin n) ≤ 2^(S.card * p.s * p.ν) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [show S.card * p.s * p.ν = (p.ν * S.card) * p.s by ring, pow_mul, pow_mul]
    have hn : n ≤ 2^p.ν := by rw [cfg.width]; exact cfg.size.le
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _
  obtain ⟨code, cl, cp⟩ := list_code n p.τ _ cfg.size hpair
  obtain ⟨pic, pl, pp⟩ := fixed_code _ hpic
  refine ⟨fun f => pic f.picture ++ code f.tagged, ?_, ?_⟩
  · intro f hf
    rw [List.length_append, pl, cl _ hf]
    ring
  · intro f g hf hg e
    obtain ⟨e₁,e₂⟩ := append_prefix pp e
    exact tagged_injective (cp _ _ hf hg e₂) e₁

end Frame

/-- Pure literal nodes go first. Since their key sets are empty,
after those nodes the dictionary is still empty. -/
theorem literal_prefix {K X Y : Type} (db : K → X) (xs : List Y)
    (v : Y → X) (ks : List (Finset K)) (input result tail : List X)
    (h : Ramsey.Decoder.decode ∅ db ks input = some (result, tail)) :
    Ramsey.Decoder.decode ∅ db (xs.map (fun _ => ∅) ++ ks) (xs.map v ++ input) =
      some (xs.map v ++ result, tail) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, Ramsey.Decoder.decode,
      Ramsey.Decoder.readOne, disjoint_empty_left, dite_true]
    simp at ih
    simp [ih]

end
end Ramsey.LowSide
