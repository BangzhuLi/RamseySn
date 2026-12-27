module

public import Mathlib.Algebra.Group.Action.End
public import Ramsey.Common
public import Ramsey.LowCode
public import Ramsey.HighSort

@[expose] public section

/-! One shared list of sampled edges per dyadic band and input letter. -/
namespace Ramsey.High
open Ramsey.Common Ramsey.Transfer Ramsey.Budget Ramsey.Frequencies Ramsey.Merging
open Finset
open scoped Classical
noncomputable section
variable {n m j B cutoff count : ℕ} {p : Parameters} {T : Tables n p}
  {a : Fin p.s → Sym n}

def band (c w : ℕ) : ℕ := c * 2 ^ Nat.log 2 (w/c)

def bands (c m : ℕ) : Finset ℕ :=
  (range (m+1)).filter fun h => c ≤ h ∧ ∃ u : ℕ, h = c * 2^u

theorem band_prop {c w : ℕ} (hc : 0 < c) (hw : c ≤ w) (hm : w ≤ m) :
    band c w ∈ bands c m ∧ band c w ≤ w ∧ w < 2*band c w := by
  have hw' : 0 < w/c := Nat.div_pos hw hc
  have hi := Nat.pow_log_le_self 2 hw'.ne'
  have hlo := Nat.lt_pow_succ_log_self (b:=2) (by decide) (w/c)
  have he : band c w ≤ w := by
    unfold band
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hc).mp hi
  have hg : c ≤ band c w := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hg, _, rfl⟩, he, ?_⟩
  have hl := (Nat.div_lt_iff_lt_mul hc).mp hlo
  rw [pow_succ] at hl
  exact hl.trans_eq (by unfold band; ac_rfl)

theorem bands_card (cfg : Good p n m j B cutoff) :
    (bands cutoff m).card ≤ p.bands := by
  rw [cfg.bands]
  apply band_count _ m B p.r cutoff cfg.slack.hr cfg.br.le cfg.pos cfg.cut
  intro h hh
  obtain ⟨hm, _, hu⟩ := mem_filter.mp hh
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hm), hu⟩

def listLimit (p : Parameters) := 2^(32*p.r)-1

structure Lists (p : Parameters) (j m c : ℕ) where
  L : ℕ → List (Fin p.d)
  width : ∀ h ∈ bands c m, (L h).length ≤ listLimit p
  price : ∀ h ∈ bands c m, h * (((L h).length+1)*(32*p.r)) ≤ graphUnit j m p.r

theorem solve (cfg : Good p n m j B cutoff)
    (ins : Input n m cutoff p T a) (x : Fin n) :
    ∃ table : Lists p j m cutoff,
      ∀ y : Fin n, cutoff ≤ (fibre ins.A x y).card →
        let L := table.L (band cutoff (fibre ins.A x y).card)
        (∀ k ∈ L, ins.g k • x = x) ∧ Solved T.present (fibre ins.A x y) ins.piece L := by
  let F := fibre ins.A x
  have hm (y : Fin n) : (F y).card ≤ m := (card_filter_le _ _).trans ins.card.le
  have bands_ok (h : ℕ) (hh : h ∈ bands cutoff m) :
      ∃ L : List (Fin p.d), L.length ≤ listLimit p ∧
        h * ((L.length+1)*(32*p.r)) ≤ graphUnit j m p.r ∧
        (∀ k ∈ L, ins.g k • x = x) ∧
        ∀ y : Fin n, h ≤ (F y).card → Solved T.present (F y) ins.piece L := by
    obtain ⟨hle, hge, _⟩ := mem_filter.mp hh
    have ht := Nat.le_of_lt_succ (mem_range.mp hle)
    have hs : m ≤ h * B ^ 7 := cfg.cut.trans (Nat.mul_le_mul_right _ hge)
    have hp := cfg.pos.trans_le hge
    let ys := (univ : Finset (Fin n)).filter fun y => h ≤ (F y).card
    have hsum : ∑ y ∈ ys, (F y).card ≤ m := by
      refine le_trans (sum_le_sum_of_subset (subset_univ _)) ?_
      exact (row_sum ins.A x).le.trans ins.card.le
    have hc : (univ : Finset (Fin p.d)).card ≤ 10*j*p.u := by simpa using cfg.slack.hd
    obtain ⟨L, hL, hfix, hsol⟩ := band_merging T.present ys F ins.piece univ ins.g x
      p.u m j h B p.r cfg.slack.hu hp cfg.slack.hj ht hs
      (by simpa using cfg.sb) cfg.br.le hc (fun _ hy => (mem_filter.mp hy).2) hsum
      (fun _ _ _ hb => (mem_filter.mp hb).2)
      (fun _ _ b hb c hcc k _ e => ins.edge b (mem_filter.mp hb).1 c (mem_filter.mp hcc).1 k e)
      (fun y hy => ins.samp.cut x y (hge.trans (mem_filter.mp hy).2))
    have hw := length_width j m p.r h L.length B cfg.jb cfg.slack.hr cfg.br.le hp hs hL
    exact ⟨L, Nat.le_pred_of_lt hw, band_charge _ _ _ _ _ ht hL,
      fun k hk => (hfix k hk).2, fun y hy => hsol y (mem_filter.mpr ⟨mem_univ _, hy⟩)⟩
  choose l hw hp hf hs using bands_ok
  let L (h : ℕ) := if hh : h ∈ bands cutoff m then l h hh else []
  have eq (h) (hh : h ∈ bands cutoff m) : L h = l h hh := by simp [L,hh]
  refine ⟨⟨L, fun h hh => by rw [eq h hh]; exact hw h hh,
    fun h hh => by rw [eq h hh]; exact hp h hh⟩, ?_⟩
  intro y hy
  obtain ⟨hh, hh', _⟩ := band_prop cfg.pos hy (hm y)
  change (∀ k ∈ L (band cutoff (F y).card), ins.g k • x = x) ∧
    Solved T.present (F y) ins.piece (L (band cutoff (F y).card))
  rw [eq _ hh]
  exact ⟨hf _ hh, hs _ hh y hh'⟩
end
end Ramsey.High
