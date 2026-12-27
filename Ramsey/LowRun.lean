module

public import Ramsey.LowFrame
public import Ramsey.HighSort
public import Mathlib.Algebra.Group.Action.End

@[expose] public section

/-!
# Actual threshold streams on a block of inputs

One sorted list per tuple and block is used across all thresholds. Nodes
below the light cutoff are sent as an initial run of pure literals. The
other nodes are decoded through pairs (sample index, input letter).
-/

namespace Ramsey.LowSide
open Finset Ramsey.Decoder Ramsey.Transfer Ramsey.Common Ramsey.Budget
open Ramsey.Assembly Ramsey.Frequencies Ramsey.HighSort
open scoped Classical
noncomputable section

variable {n s m cutoff : ℕ} {p : Parameters} {T : Tables n p}

def blockSet (T : Tables n p) (b : Fin p.q) : Finset (Fin n) :=
  {x | T.block x = b}

def schedule {S : Finset (Fin n)} (f : Frame s S) :=
  expand s f.small ++ expand s f.large

def keyPlan {S : Finset (Fin n)} (T : Tables n p) (f : Frame p.s S) :=
  (expand p.s f.small).map (fun _ => (∅ : Finset (Fin p.d × Fin n))) ++
  (expand p.s f.large).map (fun v => lowKeys T.row S f.images v.2 v.1)

def invColumn (a : Fin s → Sym n) (v : Fin s × Fin n) : Fin n := (a v.1).symm v.2

theorem expand_length (s : ℕ) (ys : List (Fin n)) :
    (expand s ys).length = ys.length * s := by
  induction ys with
  | nil => simp [expand]
  | cons x xs ih =>
    unfold expand at *
    rw [List.flatMap_cons, List.length_append, List.length_map, length_toList,
      card_univ, Fintype.card_fin, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- The large stream reads a threshold prefix of the expanded list. -/
theorem heavy_enough {a : Fin p.s → Sym n} (ins : Input n m cutoff p T a)
    (b : Fin p.q) (ys : List (Fin n))
    (hys : ∀ y ∈ ys, p.U ≤ low ins.A T.block cutoff b y)
    (hsort : ys.Pairwise (fun y z =>
      low ins.A T.block cutoff b y ≥ low ins.A T.block cutoff b z))
    (images : Fin p.s → Fin n → Fin n)
    (hi : ∀ i, ∀ z ∈ blockSet T b, images i z = a i z) :
    ∃ lit : Fin p.z → List (Fin n),
      p.u * (∑ t, (lit t).length) ≤ 2*m*(p.d * (blockSet T b).card) ∧
      ∀ (t : Fin p.z) (tail : List (Fin n)),
        let vis := ys.filter fun y => decide (t.val < low ins.A T.block cutoff b y)
        decode ∅ Prod.snd ((expand p.s vis).map
          (fun v => lowKeys T.row (blockSet T b) images v.2 v.1))
          (lit t ++ tail) =
          some ((expand p.s vis).map (invColumn a),tail) := by
  let w := low ins.A T.block cutoff b
  let f (v : Fin p.s × Fin n) : Low (Fin p.s) (Fin n) := ⟨v.1, v.2, w v.2⟩
  have hrows (i : Fin p.s) (k : Fin p.d) (e : a i * ins.g k ∈ ins.A) :
      ∃ l d, T.row i k l d := ⟨_, _, ins.row i k e⟩
  have ordered : ((expand p.s ys).map f).Pairwise (fun x y => x.wt ≥ y.wt) := by
    apply List.pairwise_map.mpr
    exact expand_pairwise (w := w) p.s hsort
  have hsamp (x : Low (Fin p.s) (Fin n)) (hx : x ∈ (expand p.s ys).map f) :
      p.u * x.wt ≤ 2*m *
        #{k | a x.i * ins.g k ∈ ins.A ∧ (a x.i * ins.g k)⁻¹ • x.y ∈ blockSet T b} := by
    obtain ⟨⟨i,y⟩, he, rfl⟩ := List.mem_map.mp hx
    have hy := hys y (mem_expand.mp he)
    simp only [blockSet, mem_filter, mem_univ, true_and]
    exact ins.samp.light b y hy i
  obtain ⟨lit,he,hc⟩ := low_from_sampling
    (G := Sym n) (X := Fin n) (I := Fin p.s) (K := Fin p.d)
    (p := p.u) (m := m) (g := ins.g) (a := a) (row := T.row)
    ins.valid ins.A hrows (blockSet T b)
    images hi ((expand p.s ys).map f) ordered (by
      intro x hx
      refine (hsamp x hx).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro k hk
      simp only [mem_filter] at hk ⊢
      exact hk) p.z
  refine ⟨fun t => lit t.val, ?_, ?_⟩
  · exact (congrArg (p.u * ·) (Fin.sum_univ_eq_sum_range (fun t => (lit t).length) p.z)).le.trans (by simpa only [Fintype.card_fin] using hc)
  · intro t tail
    have h := he t.val tail
    have e : (((expand p.s ys).map f).filter fun v => decide (t.val < v.wt)) =
        (expand p.s (ys.filter fun y => decide (t.val < w y))).map f := by
      rw [List.filter_map]
      exact congrArg (List.map f) (expand_filter p.s ys (fun y => decide (t.val < w y)))
    simp only [e, List.map_map, Function.comp_def, f] at h
    exact h

/-- All the data for one tuple and block, with a decomposed literal bill. -/
structure Run (a : Fin p.s → Sym n) (ins : Input n m cutoff p T a)
    (b : Fin p.q) where
  frame : Fin p.z → Frame p.s (blockSet T b)
  lit : Fin p.z → List (Fin n)
  fresh : ℕ
  bound : p.u * fresh ≤ 2*m*(p.d * (blockSet T b).card)
  split : (∑ t, (lit t).length) * p.ν ≤ fresh * p.ν + tailBits p ins.A T.block cutoff m b
  selected : ∀ t y,
    y ∈ pick p ins.A T.block cutoff m (.inr (b,t)) ↔
      y ∈ (frame t).small ∨ y ∈ (frame t).large
  size : ∀ t, (frame t).tagged.length = (pick p ins.A T.block cutoff m (.inr (b,t))).card
  parse : ∀ t tail, decode ∅ Prod.snd (keyPlan T (frame t)) (lit t ++ tail) =
    some ((schedule (frame t)).map (invColumn a),tail)

theorem run_exists {a : Fin p.s → Sym n} (ins : Input n m cutoff p T a)
    (b : Fin p.q) : Nonempty (Run a ins b) := by
  let w := low ins.A T.block cutoff b
  let chosen (t : Fin p.z) := pick p ins.A T.block cutoff m (.inr (b,t))
  obtain ⟨all,nd,full,hpair⟩ := sorted w
  let large := all.filter fun y => decide (p.U ≤ w y)
  let visible (t : Fin p.z) := large.filter fun y => decide (t.val < w y)
  let tiny (t : Fin p.z) := (chosen t).filter fun y => w y < p.U
  let pic (i : Fin p.s) (z : ↥(blockSet T b)) := a i z.val
  let frame (t : Fin p.z) : Frame p.s (blockSet T b) :=
    ⟨(tiny t).toList, visible t, pic⟩
  let images (i : Fin p.s) (z : Fin n) := if h : z ∈ blockSet T b then pic i ⟨z,h⟩ else z
  have hi : ∀ i, ∀ z ∈ blockSet T b, images i z = a i z := by
    intro i z hz
    simp [images, hz, pic]
  have enough (y : Fin n) (hy : y ∈ large) : p.U ≤ w y :=
    of_decide_eq_true (List.mem_filter.mp hy).2
  obtain ⟨lit,hb,hparse⟩ := heavy_enough ins b large enough
    (hpair.filter _) images hi
  let base (t : Fin p.z) := (expand p.s (tiny t).toList).map (invColumn a)
  have vis (t : Fin p.z) (y : Fin n) :
      y ∈ visible t ↔ y ∈ chosen t ∧ ¬w y < p.U := by
    have h : y ∈ chosen t ↔ t.val < w y := by
      simp [chosen, pick, w]
    simp [visible, large, full, h, and_comm]
  refine ⟨⟨frame, fun t => base t ++ lit t, ∑ t, (lit t).length, hb, ?_, ?_, ?_, ?_⟩⟩
  · have hbase : (∑ t, (base t).length) * p.ν = tailBits p ins.A T.block cutoff m b := by
      rw [sum_mul]
      unfold tailBits
      apply sum_congr rfl
      intro t _
      simp only [base, List.length_map, expand_length, length_toList]
      have e : tiny t = univ.filter (fun y => y ∈ chosen t ∧ w y < p.U) := by
        ext y
        simp [tiny]
      rw [e]
    simp only [List.length_append, sum_add_distrib, add_mul, hbase]
    exact (Nat.add_comm _ _).le
  · intro t y
    change y ∈ chosen t ↔ y ∈ (tiny t).toList ∨ y ∈ visible t
    rw [mem_toList, vis, show y ∈ tiny t ↔ y ∈ chosen t ∧ w y < p.U from mem_filter]
    by_cases e : w y < p.U <;> simp [e]
  · intro t
    have he : (visible t).toFinset = (chosen t).filter fun y => ¬w y < p.U := by
      ext y
      simp only [List.mem_toFinset, vis, mem_filter]
    have hl : (visible t).Nodup := (nd.filter _).filter _
    simp only [Frame.tagged, frame, List.length_append, List.length_map, length_toList,
      ← List.toFinset_card_of_nodup hl, he, tiny]
    exact card_filter_add_card_filter_not _
  · intro t tail
    unfold schedule keyPlan
    rw [List.map_append, List.append_assoc]
    exact literal_prefix Prod.snd _ (invColumn a) _ _ _ _ (hparse t tail)

end
end Ramsey.LowSide
