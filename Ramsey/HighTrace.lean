module

public import Ramsey.HighHeader

@[expose] public section

/-! From one sampled permutation configuration to all heavy threshold streams. -/
namespace Ramsey.High
open Ramsey.Common Ramsey.Transfer Ramsey.Budget Ramsey.Frequencies Ramsey.Merging
open Ramsey.Decoder Ramsey.HighSort Finset
open scoped Classical
noncomputable section
variable {n m j B cutoff count : ℕ} {p : Parameters} {T : Tables n p}
  {a : Fin p.s → Sym n}

def first (cfg : Good p n m j B cutoff) : Fin p.s := ⟨0,cfg.sn⟩

def readRow (T : Tables n p) (i : Fin p.s) (k : Fin p.d) : Fin p.s × Sym n :=
  if h : ∃ z : Fin p.s × Sym n, T.row i k z.1 z.2 then h.choose else (i,1)

theorem readRow_eq (ins : Input n m cutoff p T a)
    {i j : Fin p.s} {k : Fin p.d} {d : Sym n} (he : T.row i k j d) :
    readRow T i k = (j,d) := by
  have h : ∃ z : Fin p.s × Sym n, T.row i k z.1 z.2 := ⟨(j,d),he⟩
  rw [readRow, dite_eq_left h]
  have hu := ins.rowuniq _ _ _ _ _ _ h.choose_spec he
  exact Prod.ext hu.1 hu.2

def selected (es : List (Entry n m p.d)) : Finset (Fin n) :=
  (es.map Prod.fst).toFinset

def requests (s : ℕ) {d : ℕ} (es : List (Entry n m d)) : List (Fin s × Fin n) :=
  (expand s es).map fun b => (b.1,b.2.1)

def nodeKeys (T : Tables n p) (i₀ : Fin p.s)
    (tab : Lists p j m cutoff) (i : Fin p.s) (e : Entry n m p.d) : Finset (Fin p.d) :=
  highKeys T.row
    (edgesOf T.present T.left T.right (tab.L (band cutoff e.2.1.val)))
    (readRow T i₀ e.2.2).1 (readRow T i₀ e.2.2).2 e.1 i

def keys (T : Tables n p) (i₀ : Fin p.s)
    (tab : Lists p j m cutoff) (es : List (Entry n m p.d)) :=
  (expand p.s es).map fun b => nodeKeys T i₀ tab b.1 b.2

/-- An entry consists exactly of a letter, its multiplicity and one sample
identifier. Graph lists are shared within their band. -/
structure Trace (cfg : Good p n m j B cutoff)
    (ins : Input n m cutoff p T a) (x : Fin n) where
  table : Lists p j m cutoff
  es : Fin m → List (Entry n m p.d)
  labels : ∀ t, selected (p:=p) (es t) =
    (univ : Finset (Fin n)).filter (fun y => t.val < high ins.A cutoff x y)
  size : ∀ t, (es t).length = (selected (p:=p) (es t)).card
  live : ∀ t, ∀ e ∈ es t, band cutoff e.2.1.val ∈ active cutoff m t.val
  literals : Fin m → List (Fin n)
  parse : ∀ t tail, decode ∅ (fun _ => x) (keys T (first cfg) table (es t))
    (literals t ++ tail) =
      some (((requests p.s (es t)).map fun b => (a b.1).symm b.2), tail)
  charge : p.u * (∑ t, (literals t).length) ≤ 4*m*p.d

set_option maxHeartbeats 350000 in
theorem trace_exists (cfg : Good p n m j B cutoff)
    (ins : Input n m cutoff p T a) (x : Fin n) : Nonempty (Trace cfg ins x) := by
  obtain ⟨table, ht⟩ := solve cfg ins x
  let Y := {y : Fin n // cutoff ≤ (fibre ins.A x y).card}
  let F (y : Y) := fibre ins.A x y.val
  let w (y : Y) := (F y).card
  have hm (y : Y) : w y ≤ m := (card_filter_le _ _).trans ins.card.le
  let L (y : Y) := table.L (band cutoff (w y))
  obtain ⟨seed,hseed,henc⟩ := high_from_merging ins.valid (first cfg) x
    (fun y : Y => y.val) F ins.piece ins.delta T.present T.left T.right L
    (m:=m) cfg.slack.hu
    (fun _ _ hb => (mem_filter.mp hb).2)
    (fun _ b hb => ins.offset b (mem_filter.mp hb).1)
    (fun _ i k hb => ins.row i k (mem_filter.mp hb).1) ins.pair
    (fun y => (ht _ y.property).1) (fun y => (ht _ y.property).2)
    (by
      intro y J hy i
      refine (ins.samp.majority x y.val y.property J hy i).trans
        (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro k hk
      simp only [mem_filter] at hk ⊢
      exact hk)
  obtain ⟨ys,hnd,hall,hsort⟩ := sorted w
  obtain ⟨lit,hparse,hcharge⟩ :=
    henc (expand p.s ys) (expand_pairwise (w:=w) p.s hsort) m
  let mk (y : Y) : Entry n m p.d := (y.val,⟨w y,Nat.lt_succ_of_le (hm y)⟩,(seed y).1)
  let sel (t : Fin m) := ys.filter fun y => decide (t.val < w y)
  let es (t : Fin m) := (sel t).map mk
  refine ⟨⟨table, es, ?_, ?_, ?_, (fun t => lit t.val), ?_, ?_⟩⟩
  · intro t
    apply Finset.ext
    intro y
    simp only [selected, es, List.mem_toFinset, List.mem_map, sel,
      mem_filter, mem_univ, true_and, List.mem_filter, hall, decide_eq_true_eq]
    constructor
    · rintro ⟨_,⟨z,htz,rfl⟩,rfl⟩
      have hz : cutoff ≤ weight ins.A x z.val := z.property
      rw [high, ite_eq_left hz]
      exact htz
    · intro hy
      unfold high at hy
      split at hy
      · next hz =>
          exact ⟨mk ⟨y,hz⟩,⟨⟨y,hz⟩,hy,rfl⟩,rfl⟩
      · omega
  · intro t
    have hd : (sel t).Nodup := hnd.filter _
    have ht' : ((es t).map Prod.fst).Nodup := by
      rw [show es t = (sel t).map mk from rfl, List.map_map]
      exact hd.map (fun _ _ h => Subtype.ext h)
    rw [selected, List.toFinset_card_of_nodup ht']
    exact (List.length_map (f := Prod.fst)).symm
  · intro t e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have hle := of_decide_eq_true (List.mem_filter.mp hz).2
    obtain ⟨hh, _, hlt⟩ := band_prop cfg.pos z.property (hm z)
    exact mem_filter.mpr ⟨hh, lt_trans hle hlt⟩
  · intro t tail
    have hp := hparse t.val tail
    rw [expand_filter p.s ys (fun y => decide (t.val < w y))] at hp
    unfold keys requests
    rw [show es t = (sel t).map mk from rfl, expand_map, List.map_map,
      List.map_map, List.map_map]
    have hk :
        (fun b : Fin p.s × Y => nodeKeys T (first cfg) table b.1 (mk b.2)) =
        (fun b => highKeys T.row (edgesOf T.present T.left T.right (L b.2))
          (seed b.2).2.1 (seed b.2).2.2 b.2.val b.1) := by
      funext b
      unfold nodeKeys
      change highKeys T.row _ (readRow T (first cfg) (seed b.2).1).1
        (readRow T (first cfg) (seed b.2).1).2 _ _ = _
      rw [readRow_eq ins (hseed b.2)]
    simp only [Function.comp_def]
    rw [hk]
    exact hp
  · rw [Fin.sum_univ_eq_sum_range (fun u => (lit u).length) m]
    simpa only [Fintype.card_fin] using hcharge

end
end Ramsey.High
