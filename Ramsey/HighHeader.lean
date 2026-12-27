module

public import Ramsey.HighBands

@[expose] public section

/-! A prefix-free graph and seed header, valid simultaneously at all thresholds. -/
namespace Ramsey.High
open Ramsey.Common Ramsey.Transfer Ramsey.Budget Ramsey.Frequencies Ramsey.Merging
open Ramsey.LowCode Finset
open scoped Classical
noncomputable section
variable {n m j B cutoff count : ℕ} {p : Parameters}

abbrev Entry (n m d : ℕ) := Fin n × Fin (m+1) × Fin d

structure Coder (α : Type) (bound lenWidth width : ℕ) where
  send : List α → List Bool
  size : ∀ xs, xs.length ≤ bound → (send xs).length = lenWidth + width * xs.length
  unique : ∀ xs ys, xs.length ≤ bound → ys.length ≤ bound →
    List.IsPrefix (send xs) (send ys) → xs = ys

theorem mkCoder {α : Type} [Fintype α] {b l w : ℕ}
    (hb : b+1 ≤ 2^l) (hc : Fintype.card α ≤ 2^w) :
    Nonempty (Coder α b l w) := by
  obtain ⟨c,h,k⟩ := list_code b l w hb hc
  exact ⟨⟨c,h,k⟩⟩

theorem Coder.peel {α : Type} {b l w : ℕ} (c : Coder α b l w)
    {A D : List α} (ha : A.length ≤ b) (hd : D.length ≤ b)
    {xs ys : List Bool}
    (hp : List.IsPrefix (c.send A ++ xs) (c.send D ++ ys)) :
    A = D ∧ List.IsPrefix xs ys := by
  let f : {s : List α // s.length ≤ b} → List Bool := fun s => c.send s.val
  have hf (x y) : List.IsPrefix (f x) (f y) → x = y :=
    fun he => Subtype.ext (c.unique _ _ x.property y.property he)
  obtain ⟨ht, he⟩ := append_prefix (enc := f) hf
    (x := ⟨A, ha⟩) (y := ⟨D, hd⟩) (l := xs) (r := ys) hp
  exact ⟨congrArg Subtype.val ht,he⟩

def seedWidth (p : Parameters) : ℕ := p.τ + 4*p.τ + 32*p.r

structure Codec (p : Parameters) (n m : ℕ) where
  graph : Coder (Fin p.d) (listLimit p) (32*p.r) (32*p.r)
  entries : Coder (Entry n m p.d) n p.τ (seedWidth p)

def codec (cfg : Good p n m j B cutoff) : Codec p n m := by
  have hd : p.d ≤ 2^(32*p.r) :=
    (sample_width j p.d B p.r cfg.jb cfg.slack.hr cfg.br.le
      (by rw [←cfg.rate]; exact cfg.slack.hd)).le
  have ht : listLimit p + 1 ≤ 2^(32*p.r) := by
    have : 0 < (2:ℕ)^(32*p.r) := Nat.pow_pos (by decide)
    unfold listLimit
    omega
  refine ⟨Classical.choice (mkCoder ht (by simpa using hd)),
    Classical.choice (mkCoder cfg.size ?_)⟩
  simp only [Entry, Fintype.card_prod, Fintype.card_fin, seedWidth, pow_add]
  rw [mul_assoc]
  exact Nat.mul_le_mul cfg.size.le (Nat.mul_le_mul cfg.mass hd)

variable (C : Codec p n m)
def active (c m t : ℕ) := (bands c m).filter fun h => t < 2*h

def graphBits (tab : Lists p j m cutoff) (t : ℕ) : List Bool :=
  (active cutoff m t).toList.flatMap fun h => C.graph.send (tab.L h)

theorem graph_peel {tab tab' : Lists p j m cutoff} {t : ℕ} {xs ys : List Bool}
    (hp : List.IsPrefix (graphBits C tab t ++ xs) (graphBits C tab' t ++ ys)) :
    (∀ h ∈ active cutoff m t, tab.L h = tab'.L h) ∧ List.IsPrefix xs ys := by
  have aux (u : List ℕ) (hvalid : ∀ h ∈ u, h ∈ bands cutoff m) :
      List.IsPrefix ((u.flatMap fun h => C.graph.send (tab.L h)) ++ xs)
        ((u.flatMap fun h => C.graph.send (tab'.L h)) ++ ys) →
      (∀ h ∈ u, tab.L h = tab'.L h) ∧ List.IsPrefix xs ys := by
    induction u with
    | nil => exact fun he => ⟨by simp, he⟩
    | cons h us ih =>
      intro he
      have hh := hvalid h List.mem_cons_self
      simp only [List.flatMap_cons, List.append_assoc] at he
      obtain ⟨hc,hr⟩ := C.graph.peel (tab.width h hh) (tab'.width h hh) he
      obtain ⟨hu,hx⟩ := ih (fun i hi => hvalid i (List.mem_cons_of_mem _ hi)) hr
      exact ⟨by simpa using And.intro hc hu, hx⟩
  obtain ⟨hz,hy⟩ := aux (active cutoff m t).toList
    (fun _ hh => (mem_filter.mp (mem_toList.mp hh)).1) hp
  exact ⟨fun i hi => hz i (mem_toList.mpr hi),hy⟩

theorem graph_size (tab : Lists p j m cutoff) (t : ℕ) :
    (graphBits C tab t).length =
      ∑ h ∈ bands cutoff m, if t < 2*h then ((tab.L h).length+1)*(32*p.r) else 0 := by
  rw [graphBits, List.length_flatMap, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset,
    ← sum_filter]
  apply sum_congr rfl
  intro h hh
  rw [C.graph.size _ (tab.width h (mem_filter.mp hh).1)]
  ring

theorem graph_sum (cfg : Good p n m j B cutoff) (tab : Lists p j m cutoff) :
    (∑ t : Fin m, (graphBits C tab t.val).length) ≤
      2 * p.bands * graphUnit j m p.r := by
  simp_rw [graph_size]
  rw [sum_comm]
  calc
    _ ≤ ∑ _h ∈ bands cutoff m, 2 * graphUnit j m p.r := by
      apply sum_le_sum
      intro h hh
      rw [← sum_filter, sum_const, smul_eq_mul]
      have hc : #{t : Fin m | t.val < 2*h} ≤ 2*h := by
        rw [card_filter]
        exact (threshold_count m (2*h)).le.trans (min_le_right _ _)
      exact (Nat.mul_le_mul_right _ hc).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (tab.price h hh))
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (bands_card cfg)).trans_eq (by ring)

end
end Ramsey.High
