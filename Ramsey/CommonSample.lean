module

public import Ramsey.Common

@[expose] public section

/-!
# A shared sample for all directed cuts, majority rows and light blocks

All constraints are imposed before the graph and its components are chosen.
A single finite sample supplies enough directed labels for every eligible
cut and for every left-translation row in both types of channel.
-/

namespace Ramsey.CommonSample
open Finset Ramsey.Transfer Ramsey.Frequencies Ramsey.Merging
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem quota_round {m t : ℕ} (u w : ℕ) (hm : 0 < m) (ht : 0 < t) :
    ((u * w / (t * m) + 1 : ℕ) : ℝ) ≤ (u : ℝ) / m * w / t + 1 := by
  rw [Nat.cast_add, Nat.cast_one]
  apply add_le_add_left
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr ht : (0:ℝ) < t),
    le_div_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m), mul_assoc]
  exact_mod_cast Nat.div_mul_le_self (u * w) (t * m)

/-- Clear the denominator in the two-family dyadic estimate. -/
theorem select {G I J : Type*} [DecidableEq G] [Fintype I] [Fintype J]
    (U : Finset G) (P : I → G → Prop) (Q : J → G → Prop)
    (w : I → ℕ) (v : J → ℕ) (m j u e₁ e₂ : ℕ)
    (hu : 0 < u) (hum : u ≤ m) (hj : 0 < j)
    (hU : U.card ≤ j * m)
    (h₁ : Fintype.card I ≤ 2 ^ e₁) (h₂ : Fintype.card J ≤ 2 ^ e₂)
    (hw : ∀ i, w i ≤ 2 * (U.filter (P i)).card)
    (hv : ∀ i, v i ≤ (U.filter (Q i)).card)
    (hwmin : ∀ i, (12 * e₁ + 48) * m ≤ u * w i)
    (hvmin : ∀ i, (6 * e₂ + 24) * m ≤ u * v i) :
    ∃ S ⊆ U, S.card ≤ 10 * j * u ∧
      (∀ i, u * w i ≤ 4 * m * (S.filter (P i)).card) ∧
      (∀ i, u * v i ≤ 2 * m * (S.filter (Q i)).card) := by
  let T : I ⊕ J → Finset G := Sum.elim (fun i => U.filter (P i)) (fun i => U.filter (Q i))
  let quota : I ⊕ J → ℕ :=
    Sum.elim (fun i => u * w i / (4*m) + 1) (fun i => u * v i / (2*m) + 1)
  have hm := hu.trans_le hum
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht : ∀ i, T i ⊆ U := by
    intro i
    cases i <;> exact filter_subset _ _
  have hp : (0 : ℝ) ≤ (u : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm'.le
  have hp' : (u : ℝ) / m ≤ 1 := by
    rw [div_le_iff₀ hm', one_mul]
    exact_mod_cast hum
  have hcap : 2 * ((u : ℝ) / m) * U.card + 2 ≤ ((10 * j * u : ℕ) : ℝ) := by
    have h1 : (u : ℝ) / m * U.card ≤ j * (u : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm', mul_right_comm (j : ℝ), mul_comm]
      -- Compare the original difference-set size to j*m.
      exact_mod_cast Nat.mul_le_mul_right u hU
    have h2 : (1 : ℝ) ≤ (j : ℝ) * u := by exact_mod_cast Nat.mul_pos hj hu
    push_cast
    linarith
  have hw' : ∀ i, 12 * (e₁ : ℝ) + 48 ≤ (u : ℝ) / m * w i := by
    intro i
    rw [div_mul_eq_mul_div, le_div_iff₀ hm']
    exact_mod_cast hwmin i
  have hv' : ∀ i, 6 * (e₂ : ℝ) + 24 ≤ (u : ℝ) / m * v i := by
    intro i
    rw [div_mul_eq_mul_div, le_div_iff₀ hm']
    exact_mod_cast hvmin i
  have hq₁ : ∀ i, (quota (.inl i) : ℝ) ≤ (u : ℝ) / m * w i / 4 + 1 := by
    intro i
    simpa only [Nat.cast_ofNat, quota, Sum.elim_inl, Sum.elim_inr] using quota_round (t := 4) u (w i) hm (by decide)
  have hq₂ : ∀ i, (quota (.inr i) : ℝ) ≤ (u : ℝ) / m * v i / 2 + 1 := by
    intro i
    simpa only [Nat.cast_ofNat, quota, Sum.elim_inl, Sum.elim_inr] using quota_round (t := 2) u (v i) hm (by decide)
  obtain ⟨S, hS, hs, hall⟩ := Sampling.exists_sample_for_fibers U T ht hp hp'
    (10*j*u) quota e₁ e₂ w v hcap h₁ h₂ hw hv hq₁ hq₂ hw' hv'
  have inter (R : G → Prop) : S ∩ U.filter R = S.filter R := by
    ext g
    simp only [mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hS h.1, h.2⟩⟩
  refine ⟨S, hS, hs, ?_, ?_⟩
  · intro i
    have h : u*w i/(4*m)+1 ≤ (S ∩ U.filter (P i)).card := hall (.inl i)
    rw [inter] at h
    exact (Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide : 0 < 4) hm)).le.trans
      (Nat.mul_le_mul_left _ h)
  · intro i
    have h : u*v i/(2*m)+1 ≤ (S ∩ U.filter (Q i)).card := hall (.inr i)
    rw [inter] at h
    exact (Nat.lt_mul_div_succ _ (Nat.mul_pos (by decide : 0 < 2) hm)).le.trans
      (Nat.mul_le_mul_left _ h)

open Ramsey.Common Ramsey.Budget

variable {n m j B cutoff : ℕ} {p : Parameters}

private theorem heavy_mass (cfg : Good p n m j B cutoff)
    {w : ℕ} (hw : cutoff ≤ w) : (12 * (4*B) + 48) * m ≤ p.u * w := by
  have hb : 16 ≤ B := cfg.tlarge.trans cfg.tb
  have h : 12 * (4*B) + 48 ≤ B^5 := by
    have h₁ := Nat.mul_le_mul_right B (Nat.pow_le_pow_left hb 4)
    rw [pow_succ B 4]
    omega
  calc
    _ ≤ B^5 * (cutoff * B^7) := Nat.mul_le_mul h cfg.cut
    _ = B^12 * cutoff := by rw [show (12:ℕ) = 5+7 by rfl, pow_add]; ac_rfl
    _ ≤ p.u * w := by rw [cfg.rate]; exact Nat.mul_le_mul_left _ hw

private theorem light_mass (cfg : Good p n m j B cutoff)
    {v : ℕ} (hv : p.U ≤ v) : (6 * (6*p.τ) + 24) * m ≤ p.u * v := by
  have h : 6 * (6*p.τ) + 24 ≤ 100*p.τ := by have := cfg.tlarge; omega
  calc
    _ ≤ 100*p.τ*m := Nat.mul_le_mul_right _ h
    _ ≤ p.U * p.u := cfg.large
    _ ≤ p.u * v := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hv

abbrev Heavy (n s : ℕ) := Fin n × Fin n × Finset (Fin s) × Option (Fin s)
abbrev Light (n q s : ℕ) := Fin q × Fin n × Fin s

private theorem heavy_bits (cfg : Good p n m j B cutoff) :
    Fintype.card (Heavy n p.s) ≤ 2 ^ (4*B) := by
  have h : n ≤ 2 ^ B := cfg.size.le.trans (Nat.pow_le_pow_right (by decide) cfg.tb)
  have hs : 2 ^ p.s ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) cfg.sb
  have hs' : p.s + 1 ≤ 2 ^ B := Nat.le_trans Nat.lt_two_pow_self hs
  simp only [Heavy, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_option]
  calc
    _ ≤ 2^B * (2^B * (2^B * 2^B)) := Nat.mul_le_mul h (Nat.mul_le_mul h (Nat.mul_le_mul hs hs'))
    _ = 2^(4*B) := by rw [← pow_add, ← pow_add, ← pow_add, show B+(B+(B+B)) = 4*B by omega]

private theorem light_bits (cfg : Good p n m j B cutoff) :
    Fintype.card (Light n p.q p.s) ≤ 2 ^ (6*p.τ) := by
  have h : B ≤ 2 ^ p.τ := cfg.br.le.trans (Nat.pow_le_pow_right (by decide) cfg.rt)
  simp only [Light, Fintype.card_prod, Fintype.card_fin, cfg.blocks]
  calc
    _ ≤ (2^p.τ)^4 * (2^p.τ * 2^p.τ) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h 4) (Nat.mul_le_mul cfg.size.le (cfg.sb.trans h))
    _ = 2^(6*p.τ) := by rw [← pow_mul, ← pow_add, ← pow_add,
        show p.τ*4 + (p.τ+p.τ) = 6*p.τ by omega]

/-- Every positive light contribution comes from a unique preimage in the block.
Allowing heavy preimages only increases the candidate set. -/
theorem light_candidates (A : Finset (Sym n)) (block : Fin n → Fin p.q)
    (b : Fin p.q) (y : Fin n) (i : Sym n) (ha : i ∈ A) :
    low A block cutoff b y ≤
      ((diff A).filter (fun g => i * g ∈ A ∧ block ((i * g)⁻¹ y) = b)).card := by
  let C := A.filter (fun c => block (c⁻¹ y) = b)
  have hc : low A block cutoff b y ≤ C.card := by
    calc
      _ ≤ ∑ x : Fin n with block x = b, Frequencies.weight A x y := by
        apply sum_le_sum
        intro x _
        split <;> simp
      _ = ∑ x : Fin n with block x = b, #{c ∈ A | c⁻¹ y = x} := by
        apply sum_congr rfl
        intro x _
        unfold Frequencies.weight
        apply congrArg Finset.card
        ext c
        simp only [mem_filter]
        exact and_congr_right fun _ => c.eq_symm_apply.symm.trans eq_comm
      _ = C.card := by
        rw [sum_card_fiberwise_eq_card_filter A _ (fun c => c⁻¹ y)]
        simp [C]
  have ht := row_candidate_count C (diff A) i
    (fun _ h => mem_diff_of_mem ha (mem_filter.mp h).1)
  rw [← ht] at hc
  simpa only [C, mem_filter] using hc

def eligible (A : Finset (Sym n)) (piece : Sym n → Fin p.s) (u₀ : ℕ) :
    Heavy n p.s → Prop
  | (x,y,J,none) => u₀ ≤ (fibre A x y).card ∧ (part (fibre A x y) piece J).Nonempty ∧
      2 * (part (fibre A x y) piece J).card ≤ (fibre A x y).card
  | (x,y,J,some _) => u₀ ≤ (fibre A x y).card ∧
      (fibre A x y).card < 2 * (part (fibre A x y) piece J).card

def allowed (A : Finset (Sym n)) (a : Fin p.s → Sym n) (piece : Sym n → Fin p.s) :
    Heavy n p.s → Sym n → Prop
  | (x,y,J,none) => cutDifference (fibre A x y) piece J
  | (x,y,J,some i) => fun g => a i * g ∈ part (fibre A x y) piece J

private theorem heavy_candidates (A : Finset (Sym n)) (a : Fin p.s → Sym n)
    (ha : ∀ i, a i ∈ A) (piece : Sym n → Fin p.s)
    (z : Heavy n p.s) (hz : eligible (p := p) A piece cutoff z) :
    (fibre A z.1 z.2.1).card ≤ 2 * ((diff A).filter (allowed (p := p) A a piece z)).card := by
  rcases z with ⟨x, y, J, _ | i⟩
  · exact cut_candidate_count (fibre A x y) (diff A) piece J
      (fun _ h _ h' => mem_diff_of_mem (mem_filter.mp h).1 (mem_filter.mp h').1)
      hz.2.1 hz.2.2
  · have h := row_candidate_count (part (fibre A x y) piece J) (diff A) (a i)
      (fun _ h => mem_diff_of_mem (ha i) (by simp only [part, fibre, mem_filter] at h; exact h.1.1))
    have e : (diff A).filter (allowed (p := p) A a piece (x,y,J,some i)) =
        ((diff A).filter fun g => a i * g ∈ part (fibre A x y) piece J) := by
      ext g
      simp only [mem_filter]
      rfl
    rw [e]
    refine hz.2.le.trans (Nat.mul_le_mul_left _ (h.ge.trans (card_le_card ?_)))
    intro g hg
    simp only [mem_filter] at hg ⊢
    exact hg

/-- A fixed-size list of slots can hold all labels, with arbitrary padding.
Every predicate on labels keeps at least its original multiplicity. -/
theorem place_labels {G : Type*} [One G] (S : Finset G) (d : ℕ) (hd : S.card ≤ d) :
    ∃ g : Fin d → G, ∀ R : G → Prop,
      (S.filter R).card ≤ #{k | R (g k)} := by
  let f : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let e : ↥S → Fin d := fun t => ⟨(f t).val, (f t).isLt.trans_le hd⟩
  have hi : Function.Injective e := fun _ _ h => f.injective (Fin.ext (congrArg (@Fin.val d) h))
  let g : Fin d → G := fun k => if h : ∃ t, e t = k then (Classical.choose h).val else 1
  refine ⟨g, fun R => ?_⟩
  have hs : S.filter R ⊆ (univ.filter fun k => R (g k)).image g := by
    intro t ht
    obtain ⟨ht, hr⟩ := mem_filter.mp ht
    have he : g (e ⟨t, ht⟩) = t := by
      have he : ∃ z, e z = e ⟨t, ht⟩ := ⟨_, rfl⟩
      unfold g
      rw [dite_eq_left he, hi (Classical.choose_spec he)]
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hr⟩, he⟩
  exact (card_le_card hs).trans card_image_le

end
end Ramsey.CommonSample

namespace Ramsey.Common
open Finset Ramsey.CommonSample Ramsey.Budget Ramsey.Transfer Ramsey.Merging Ramsey.Frequencies
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Simultaneous existence of a single numbered sample with all three guarantees. -/
theorem sample_exists {n m j B cutoff : ℕ} {p : Parameters}
    (cfg : Good p n m j B cutoff) (A : Finset (Sym n)) (_hm : A.card = m)
    (hs : (diff A).card ≤ j*m) (a : Fin p.s → Sym n) (ha : ∀ i, a i ∈ A)
    (piece : Sym n → Fin p.s) (block : Fin n → Fin p.q) :
    ∃ g, Enough p m cutoff A a piece block g := by
  let H := {z : Heavy n p.s // eligible (p := p) A piece cutoff z}
  let L := {z : Light n p.q p.s // p.U ≤ low A block cutoff z.1 z.2.1}
  let P : H → Sym n → Prop := fun z => allowed (p := p) A a piece z.val
  let Q : L → Sym n → Prop := fun z g =>
    a z.val.2.2 * g ∈ A ∧ block ((a z.val.2.2 * g)⁻¹ z.val.2.1) = z.val.1
  let w : H → ℕ := fun z => (fibre A z.val.1 z.val.2.1).card
  let v : L → ℕ := fun z => low A block cutoff z.val.1 z.val.2.1
  have hc : Fintype.card H ≤ 2^(4*B) :=
    (Fintype.card_subtype_le _).trans (heavy_bits cfg)
  have hl : Fintype.card L ≤ 2^(6*p.τ) :=
    (Fintype.card_subtype_le _).trans (light_bits cfg)
  have hw : ∀ z : H, (12 * (4*B) + 48) * m ≤ p.u * w z := by
    rintro ⟨⟨x, y, J, _ | i⟩, hz⟩ <;> exact heavy_mass cfg hz.1
  have hv : ∀ z : L, (6 * (6*p.τ) + 24) * m ≤ p.u * v z :=
    fun z => light_mass cfg z.property
  obtain ⟨S, _, hS, hH, hL⟩ := Ramsey.CommonSample.select (diff A) P Q w v m j p.u
    (4*B) (6*p.τ) cfg.slack.hu cfg.sample cfg.slack.hj hs hc hl
    (fun z => heavy_candidates (p := p) (cutoff := cutoff) A a ha piece z.val z.property)
    (fun z => (light_candidates (p := p) (cutoff := cutoff) A block z.val.1 z.val.2.1 _
      (ha z.val.2.2)).trans (card_le_card (by
        intro g h
        simp only [mem_filter] at h ⊢
        exact h)))
    hw hv
  obtain ⟨g, hg⟩ := place_labels S p.d (hS.trans cfg.cap.ge)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y hh J hn hj
    let z : H := ⟨(x,y,J,none), hh, hn, hj⟩
    exact (hH z).trans (Nat.mul_le_mul_left _ (hg (P z)))
  · intro x y hh J hj i
    let z : H := ⟨(x,y,J,some i), hh, hj⟩
    refine (hH z).trans (Nat.mul_le_mul_left _ ((hg (P z)).trans (card_le_card ?_)))
    intro k hk
    simp only [mem_filter] at hk ⊢
    exact hk
  · intro b y hh i
    let z : L := ⟨(b,y,i), hh⟩
    refine (hL z).trans (Nat.mul_le_mul_left _ ((hg (Q z)).trans (card_le_card ?_)))
    intro k hk
    simp only [mem_filter] at hk ⊢
    exact hk

end
end Ramsey.Common
