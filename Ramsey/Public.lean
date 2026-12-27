module

public import Ramsey.Parameters
public import Ramsey.Reduction

@[expose] public section

/-!
# Encoding the public information

The two tables store dictionary offsets, never the sampled permutations.
Empty entries are included in the cost. The group multiplication order
in `materialise` matters for the later decoder.
-/
namespace Ramsey.Fixed
open Finset Ramsey.Transfer Ramsey.Budget Ramsey.Scales Ramsey.Common
open scoped Classical
noncomputable section

variable {n m j s r : ℕ} {p : Parameters}

abbrev Book (p : Parameters) (D : Finset (Sym n)) :=
  (Fin n → Fin p.q) ×
  (Fin p.s → Fin p.d → Option (Fin p.s × ↥D)) ×
  (Fin p.d → Fin p.s → Fin p.s → Option (↥D × ↥D))

variable {D : Finset (Sym n)}

def tables (b : Book p D) : Tables n p where
  block := b.1
  row := fun i k l d => ∃ v : ↥D, b.2.1 i k = some (l,v) ∧ d = v.val
  present := fun k i l => (b.2.2 k i l).isSome
  left := fun k i l => ((b.2.2 k i l).map fun v => v.1.val).getD 1
  right := fun k i l => ((b.2.2 k i l).map fun v => v.2.val).getD 1

theorem materialise {cut : ℕ} (A : Finset (Sym n)) (hm : A.card = m)
    (a : Fin p.s → Sym n) (piece : Sym n → Fin p.s)
    (off : ∀ b ∈ A, b * (a (piece b))⁻¹ ∈ D)
    (block : Fin n → Fin p.q) (bal : ∀ b y, Frequencies.low A block cut b y ≤ p.z)
    (g : Fin p.d → Sym n) (en : Enough p m cut A a piece block g) :
    ∃ b : Book p D, Nonempty (Input n m cut p (tables b) a) := by
  classical
  let d (y : Sym n) := y * (a (piece y))⁻¹
  have de (y : Sym n) : d y * a (piece y) = y := by simp [d, mul_assoc]
  let rows (i : Fin p.s) (k : Fin p.d) : Option (Fin p.s × ↥D) :=
    if h : a i * g k ∈ A then some (piece (a i * g k), ⟨d (a i * g k), off _ h⟩)
    else none
  let R (k : Fin p.d) (i l : Fin p.s) (v : ↥D × ↥D) :=
    (v.1.val * a i)⁻¹ * (v.2.val * a l) = g k
  let pairs (k : Fin p.d) (i l : Fin p.s) : Option (↥D × ↥D) :=
    if h : ∃ v, R k i l v then some h.choose else none
  let b : Book p D := (block, rows, pairs)
  refine ⟨b, ⟨⟨A, hm, piece, d, g, bal, en, fun y _ => de y, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro i k l e he
    obtain ⟨v, hv, rfl⟩ := he
    change rows i k = some (l,v) at hv
    unfold rows at hv
    split at hv
    · cases hv
      exact (de _).symm
    · contradiction
  · intro i k hk
    exact ⟨⟨d _, off _ hk⟩, by change rows i k = _; simp [rows,hk], rfl⟩
  · intro i k l e l' e' he he'
    obtain ⟨v,hv,rfl⟩ := he
    obtain ⟨w,hw,rfl⟩ := he'
    have h := Option.some.inj (hv.symm.trans hw)
    cases h
    exact ⟨rfl,rfl⟩
  · intro k i l hp
    by_cases hh : ∃ v, R k i l v
    · have hx := hh.choose_spec
      simp only [b, tables, pairs, dite_eq_left hh]
      exact hx
    · simp only [b, tables, pairs, dite_eq_right hh] at hp
      contradiction
  · intro y hy z hz k hk
    have hh : ∃ v, R k (piece y) (piece z) v :=
      ⟨(⟨d y, off _ hy⟩, ⟨d z, off _ hz⟩), by
        change (d y * a (piece y))⁻¹ * (d z * a (piece z)) = _
        rw [de,de,hk]⟩
    simp only [b, tables, pairs, dite_eq_left hh]
    rfl

/-- Pad the distinct representatives by repetitions. Every row is still
an element of the target, including unused rows. -/
theorem enumerate (A : Finset (Sym n)) (ha : 0 < A.card)
    (rep : ↥A → ↥A) (hs : (univ.image rep).card ≤ s) :
    ∃ a : Fin s → Sym n, (∀ i, a i ∈ A) ∧ ∃ piece : Sym n → Fin s,
      ∀ x : ↥A, a (piece x.val) = (rep x).val := by
  classical
  obtain ⟨y,hy⟩ := Finset.card_pos.mp ha
  let U := univ.image rep
  let e := Fintype.equivFin ↥U
  have hc : Fintype.card ↥U ≤ s := by rw [Fintype.card_coe]; exact hs
  let pos (x : ↥A) := Fin.castLE hc (e ⟨rep x, mem_image_of_mem _ (mem_univ x)⟩)
  let a (i : Fin s) : ↥A :=
    if h : i.val < Fintype.card ↥U then (e.symm ⟨i.val,h⟩).val else ⟨y,hy⟩
  let piece (g : Sym n) := pos (if h : g ∈ A then ⟨g,h⟩ else ⟨y,hy⟩)
  refine ⟨fun i => (a i).val, fun i => (a i).property, piece, ?_⟩
  intro x
  have he : piece x.val = pos x := by simp [piece, x.property]
  rw [he]
  have hv : (pos x).val < Fintype.card ↥U :=
    (e ⟨rep x, mem_image_of_mem _ (mem_univ x)⟩).isLt
  simp only [a, dite_eq_left hv]
  have hv' : (⟨(pos x).val, hv⟩ : Fin (Fintype.card ↥U)) =
      e ⟨rep x, mem_image_of_mem _ (mem_univ x)⟩ := rfl
  rw [hv',e.symm_apply_apply]

theorem book_card (D : Finset (Sym n)) (p : Parameters) :
    Fintype.card (Book p D) =
      p.q^n * (((p.s * D.card + 1)^p.d)^p.s *
        (((D.card * D.card + 1)^p.s)^p.s)^p.d) := by
  simp [Book]

end
end Ramsey.Fixed
