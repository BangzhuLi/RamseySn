module

public import Ramsey.HighTrace

@[expose] public section

/-! Construct all heavy channels of a packet from the shared sample tables. -/
namespace Ramsey.High
open Ramsey.Common Ramsey.Transfer Ramsey.Budget Ramsey.Frequencies Ramsey.Merging
open Ramsey.Decoder Ramsey.HighSort Ramsey.Transport Ramsey.Assembly Finset
open scoped Classical
noncomputable section
variable {n m j B cutoff count : ℕ} {p : Parameters} {T : Tables n p}
  {centre : Fin count → Fin p.s → Sym n}

structure HighData (p : Parameters) (j : ℕ)
    {centre : Fin count → Fin p.s → Sym n} {T : Tables n p}
    (ins : ∀ x, Input n m cutoff p T (centre x)) where
  msg : (Fin n × Fin m) → Channel centre
  sets : ∀ r t, (msg t).selected r = pick p (ins r).A T.block cutoff m (.inl t)
  headers : ∀ r, (∑ t, ((msg t).header r).length) ≤
    Fintype.card (Fin n × Fin m) * p.τ + (∑ t, ((msg t).selected r).card)*(p.τ+4*p.τ) +
      2*n*p.bands*graphUnit j m p.r + n*m*(32*p.r)
  highBound : ∀ r x, p.u * (∑ t, ((msg (x,t)).literals r).length) ≤ 4*m*p.d

variable (cfg : Good p n m j B cutoff)
    (ins : ∀ r, Input n m cutoff p T (centre r))
    (tr : ∀ r x, Trace cfg (ins r) x)

def head (r : Fin count) (x : Fin n) (t : Fin m) :=
  graphBits (codec cfg) (tr r x).table t.val ++
    (codec cfg).entries.send ((tr r x).es t)

theorem es_bound (r : Fin count) (x : Fin n) (t : Fin m) :
    ((tr r x).es t).length ≤ n := by
  rw [(tr r x).size t]
  exact (card_le_univ _).trans (Fintype.card_fin _).le

def channel (q : Fin n × Fin m) : Channel centre where
  Key := Fin p.d
  initial := fun _ => q.1
  header := fun r => head cfg ins tr r q.1 q.2
  selected := fun r => selected (p:=p) ((tr r q.1).es q.2)
  schedule := fun r => requests p.s ((tr r q.1).es q.2)
  keys := fun r => keys T (first cfg) (tr r q.1).table ((tr r q.1).es q.2)
  literals := fun r => (tr r q.1).literals q.2
  publicData := by
    intro r r' hp
    obtain ⟨he, hc⟩ := graph_peel (codec cfg) hp
    have h := (codec cfg).entries.unique _ _ (es_bound cfg ins tr r _ _)
      (es_bound cfg ins tr r' _ _) hc
    have heq : graphBits (codec cfg) (tr r q.1).table q.2.val =
        graphBits (codec cfg) (tr r' q.1).table q.2.val := by
      apply List.flatMap_congr
      intro i hi
      rw [he i (mem_toList.mp hi)]
    unfold head
    rw [← h,heq]
    refine ⟨rfl,rfl,rfl,?_⟩
    apply List.map_inj_left.mpr
    intro b hb
    have hlive := (tr r q.1).live q.2 b.2
      (mem_expand.mp (show (b.1,b.2) ∈ _ from hb))
    unfold nodeKeys
    rw [he _ hlive]
  requests := by
    intro r z hz i
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact List.mem_map.mpr ⟨(i,e),mem_expand.mpr he,rfl⟩
  parse := fun r => (tr r q.1).parse q.2

theorem length_eq (r : Fin count) (q : Fin n × Fin m) :
    ((channel cfg ins tr q).header r).length =
      (graphBits (codec cfg) (tr r q.1).table q.2.val).length +
        (p.τ + seedWidth p * ((channel cfg ins tr q).selected r).card) := by
  change (head cfg ins tr r q.1 q.2).length = _
  rw [head, List.length_append, (codec cfg).entries.size _ (es_bound cfg ins tr r q.1 q.2),
    (tr r q.1).size q.2]
  rfl

theorem charged (r : Fin count) :
    (∑ q, ((channel cfg ins tr q).header r).length) ≤
      Fintype.card (Fin n × Fin m) * p.τ +
      (∑ q, ((channel cfg ins tr q).selected r).card)*(p.τ+4*p.τ) +
      2*n*p.bands*graphUnit j m p.r + n*m*(32*p.r) := by
  have gh : (∑ q : Fin n × Fin m,
      (graphBits (codec cfg) (tr r q.1).table q.2.val).length) ≤
      2*n*p.bands*graphUnit j m p.r := by
    rw [Fintype.sum_prod_type]
    refine le_trans (sum_le_sum fun x _ => graph_sum (codec cfg) cfg (tr r x).table) ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact le_of_eq (by ring)
  have se : (∑ q, ((channel cfg ins tr q).selected r).card) ≤ n*m := by
    rw [Fintype.sum_prod_type]
    have per (i : Fin n) :
        (∑ t, ((channel cfg ins tr (i,t)).selected r).card) ≤ m := by
      change (∑ t, (selected (p:=p) ((tr r i).es t)).card) ≤ m
      have h := seeds_per_row (ins r).A cutoff i
      rw [(ins r).card] at h
      apply le_trans _ h
      apply sum_le_sum
      intro t _
      exact le_of_eq (congrArg Finset.card ((tr r i).labels t))
    refine le_trans (sum_le_sum (fun i _ => per i)) ?_
    simp
  simp_rw [length_eq cfg ins tr r]
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum]
  conv_lhs => rw [seedWidth, add_mul]
  have hse := Nat.mul_le_mul_right (32*p.r) se
  rw [mul_comm (32*p.r), mul_comm (p.τ+4*p.τ)]
  omega

def build (cfg : Good p n m j B cutoff) (ins : ∀ r, Input n m cutoff p T (centre r)) :
    HighData p j ins := by
  let tr := fun r x => Classical.choice (trace_exists cfg (ins r) x)
  refine ⟨channel cfg ins tr, ?_, charged cfg ins tr, ?_⟩
  · intro r t
    cases t with
    | mk i t => exact (tr r i).labels t
  · intro r x
    exact (tr r x).charge

end
end Ramsey.High
