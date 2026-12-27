module

public import Ramsey.Tails
public import Ramsey.Balancing
public import Ramsey.Transfer

@[expose] public section

/-!
# A seed and sampled differences for local counting

When the ambient container is small, one can afford to describe b/L vertices
and O(k L²) differences. The labels that hit the chosen vertices many times
determine a pool of size O(k b), with no extra logarithmic factor.
-/

namespace Ramsey.Local
open Finset Ramsey.Transfer
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {G : Type} [Group G] [DecidableEq G]

omit [Group G] [DecidableEq G] in
/-- A binomial estimate by a weighted sum of subsets. -/
theorem choose_pool (U : Finset G) (a b : ℕ) (ha : 0 < a) (hu : U.card ≤ a*b) :
    (U.powersetCard b).card ≤ (3*a)^b := by
  have hpos : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hx : (0:ℝ) ≤ (a:ℝ)⁻¹ := (inv_pos.mpr hpos).le
  have ht : (1 + (a:ℝ)⁻¹) ^ a ≤ 3 := by
    simpa [Balancing.base, one_div] using Balancing.base_pow 1 a (by decide) ha
  have hc : ((U.powersetCard b).card : ℝ) * (a:ℝ)⁻¹ ^ b ≤ 3 ^ b := by
    calc
      _ = ∑ _W ∈ U.powersetCard b, (a:ℝ)⁻¹ ^ b := by
        rw [sum_const, nsmul_eq_mul]
      _ = ∑ W ∈ U.powersetCard b, ∏ _x ∈ W, (a:ℝ)⁻¹ := by
        apply sum_congr rfl
        intro W hW
        rw [prod_const, (mem_powersetCard.mp hW).2]
      _ ≤ ∑ W ∈ U.powerset, ∏ _x ∈ W, (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg
          (fun _ hw => mem_powerset.mpr (mem_powersetCard.mp hw).1)
          (fun _ _ _ => by rw [prod_const]; exact pow_nonneg hx _)
      _ = (1 + (a:ℝ)⁻¹) ^ U.card := by
        rw [← prod_one_add (f := fun _ : G => (a:ℝ)⁻¹) U, prod_const]
      _ ≤ (1 + (a:ℝ)⁻¹) ^ (a*b) := pow_le_pow_right₀ (le_add_of_nonneg_right hx) hu
      _ ≤ 3 ^ b := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (add_nonneg zero_le_one hx) _) ht b
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hpos _), ← mul_pow] at hc
  exact_mod_cast hc

/-- All nonempty subsets that can be sent as a padded string of length t. -/
def codes (Y : Finset G) (t : ℕ) : Finset (Finset G) :=
  univ.image fun f : Fin t → ↥Y => univ.image fun i => (f i).val

omit [Group G] in
theorem codes_card (Y : Finset G) (t : ℕ) : (codes Y t).card ≤ Y.card ^ t := by
  unfold codes
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

omit [Group G] in
theorem mem_codes {Y S : Finset G} {t : ℕ} (hY : S ⊆ Y) (hS : S.Nonempty)
    (ht : S.card ≤ t) : S ∈ codes Y t := by
  obtain ⟨s, hs⟩ := hS
  let f : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let e : ↥S → Fin t := fun z => ⟨(f z).val, (f z).isLt.trans_le ht⟩
  have hi : Function.Injective e := fun _ _ h => f.injective (Fin.ext (congrArg (@Fin.val t) h))
  let g : Fin t → ↥S := fun i =>
    if h : ∃ z, e z = i then Classical.choose h else ⟨s, hs⟩
  let code : Fin t → ↥Y := fun i => ⟨(g i).val, hY (g i).property⟩
  refine mem_image.mpr ⟨code, mem_univ _, ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (g i).property
  · intro h
    let z : ↥S := ⟨x, h⟩
    refine mem_image.mpr ⟨e z, mem_univ _, ?_⟩
    have he : ∃ a, e a = e z := ⟨z, rfl⟩
    change (g (e z)).val = x
    unfold g
    rw [dite_eq_left he, hi (Classical.choose_spec he)]

def incident (B : Finset G) (x : G) := B.image fun y => y⁻¹ * x

theorem incident_card (B : Finset G) (x : G) : (incident B x).card = B.card :=
  card_image_of_injective B (fun _ _ h => inv_inj.mp (mul_right_cancel h))

def pool (Y B S : Finset G) (q : ℕ) := Y.filter fun x => q ≤ (S ∩ incident B x).card

/-- A single label arises from at most one target per seed vertex. -/
theorem pool_charge (Y B S : Finset G) (q : ℕ) :
    (pool Y B S q).card * q ≤ S.card * B.card := by
  let V := pool Y B S q
  have row (g : G) : #{x ∈ V | g ∈ incident B x} ≤ B.card := by
    refine card_le_card_of_injOn (fun x => x * g⁻¹) ?_ (fun _ _ _ _ h => mul_right_cancel h)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_filter.mp hx).2
    simpa [mul_assoc] using hy
  calc
    _ = ∑ _x ∈ V, q := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ V, (S ∩ incident B x).card := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ = ∑ x ∈ V, ∑ g ∈ S, if g ∈ incident B x then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← card_filter]
      exact congrArg Finset.card (by ext; simp)
    _ = ∑ g ∈ S, #{x ∈ V | g ∈ incident B x} := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => (card_filter _ _).symm)
    _ ≤ ∑ _g ∈ S, B.card := sum_le_sum fun g _ => row g
    _ = S.card * B.card := by rw [sum_const, smul_eq_mul]


private theorem seed_lower (b L : ℕ) (hL : 1 ≤ L) (hb : 64*L^2 ≤ b) :
    0 < b/L ∧ b ≤ 2*L*(b/L) := by
  have h₀ : L ≤ b := by
    have := Nat.pow_le_pow_right hL (by decide : 1 ≤ 2)
    rw [pow_one] at this
    omega
  have h₁ : 1 ≤ b/L := (Nat.le_div_iff_mul_le hL).mpr (by simpa using h₀)
  have h₂ := Nat.lt_mul_div_succ b hL
  have h₃ := Nat.mul_le_mul_left L h₁
  rw [mul_add, mul_one] at h₂
  rw [mul_one] at h₃
  rw [mul_assoc]
  omega

private theorem seed_quota (b L : ℕ) (hL : 1 ≤ L) (hb : 64*L^2 ≤ b) :
    3 * (10*L + (L+1) + 2) * b ≤ 2 * (64 * L^2) * (b/L) := by
  calc
    _ ≤ 64 * L * (2 * L * (b/L)) :=
      Nat.mul_le_mul (by omega) (seed_lower b L hL hb).2
    _ = _ := by ring

private theorem sample_cap (b k L d : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hb : 64*L^2 ≤ b) (hd : d ≤ k*b) :
    2 * ((64*(L:ℝ)^2)/b) * d + 2 ≤ ((256*k*L^2:ℕ):ℝ) := by
  have hb0 : 0 < b := (Nat.mul_pos (by decide : 0 < 64) (Nat.pow_pos hL)).trans_le hb
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb0
  have h1 : (64*(L:ℝ)^2)/b * d ≤ 64*(L:ℝ)^2*k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb', mul_assoc (64*(L:ℝ)^2) (k:ℝ) (b:ℝ)]
    have h : (d:ℝ) ≤ (k:ℝ) * b := by exact_mod_cast hd
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h2 : (1:ℝ) ≤ (k:ℝ)*L^2 := by
    exact_mod_cast Nat.mul_pos hk (Nat.pow_pos hL : 0 < L^2)
  push_cast
  linarith

/-- A seed of b/L points and O(k L²) labels determine a pool of size O(k b). -/
theorem compress (W : Finset G) (b k L : ℕ)
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hb : 64*L^2 ≤ b) (hL' : b ≤ 2^L)
    (hm : W.card = b) (hd : (diff W).card ≤ k*b) :
    ∃ B ⊆ W, ∃ S ⊆ diff W, B.Nonempty ∧ B.card = b/L ∧
      S.Nonempty ∧ S.card ≤ 256*k*L^2 ∧
      ∀ x ∈ W, 10*L ≤ (S ∩ incident B x).card := by
  have hb0 : 0 < b := (Nat.mul_pos (by decide : 0 < 64) (Nat.pow_pos hL)).trans_le hb
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb0
  obtain ⟨B, hB, he⟩ := exists_subset_card_eq ((Nat.div_le_self b L).trans hm.ge)
  let T : ↥W → Finset G := fun x => incident B x.val
  have ht : ∀ x, T x ⊆ diff W := by
    intro x g hg
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hg
    exact mem_diff_of_mem (hB hy) x.property
  let p : ℝ := 64*(L:ℝ)^2 / b
  have hp : 0 ≤ p := div_nonneg (by positivity) hb'.le
  have hp' : p ≤ 1 := by
    rw [show p = 64*(L:ℝ)^2 / b by rfl, div_le_iff₀ hb', one_mul]
    exact_mod_cast hb
  have hc := Sampling.class_bits (I := ↥W) L (by simpa [hm] using hL')
  have hq (x : ↥W) : 3 * (((10*L:ℕ):ℝ) + ((L+1:ℕ):ℝ) + 2) ≤ 2*p*(T x).card := by
    unfold T p
    rw [incident_card, he, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hb']
    exact_mod_cast seed_quota b L hL hb
  obtain ⟨S,hS,hs,hits⟩ := Sampling.exists_sample_of_bits
    (diff W) T ht hp hp' (256*k*L^2) (fun _ => 10*L) (fun _ => L+1)
    (sample_cap b k L _ hk hL hb hd) (hc.trans (by norm_num)) hq
  have hpos : B.Nonempty := card_pos.mp (he.symm ▸ (seed_lower b L hL hb).1)
  obtain ⟨x,hx⟩ := hpos
  have hs0 : S.Nonempty := card_pos.mp
    ((Nat.mul_pos (by decide : 0 < 10) hL).trans_le
      ((hits ⟨x,hB hx⟩).trans (card_le_card inter_subset_left)))
  exact ⟨B, hB, S, hS, ⟨x,hx⟩, he, hs0, hs, fun x h => hits ⟨x,h⟩⟩

theorem pool_small (Y B S : Finset G) (b k L : ℕ) (hL : 1 ≤ L)
    (hB : B.card ≤ b/L) (hS : S.card ≤ 256*k*L^2) :
    (pool Y B S (10*L)).card ≤ 32*k*b := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 10) hL)
  calc
    _ ≤ S.card * B.card := pool_charge Y B S _
    _ ≤ (256*k*L^2)*(b/L) := Nat.mul_le_mul hS hB
    _ = (256*k*L)*(L*(b/L)) := by ring
    _ ≤ (320*k*L)*b := Nat.mul_le_mul
      (Nat.mul_le_mul_right L (Nat.mul_le_mul_right k (by decide))) (Nat.mul_div_le b L)
    _ = _ := by ring

omit [Group G] in
theorem code_length {Y B : Finset G} {t : ℕ} (h : B ∈ codes Y t) : B.card ≤ t := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp h
  exact card_image_le.trans_eq (card_fin _)

/-- Counting restricted to a fixed container. The logarithmic overhead of a
global proper-colouring count is replaced by a seed of b/L vertices. -/
theorem local_count (Y : Finset G) (b k L : ℕ) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hb : 64*L^2 ≤ b) (hb' : b ≤ 2^L) :
    (batch Y b k).card ≤ Y.card ^ (b / L + 512*k*L^2) * (96*k)^b := by
  let X := codes Y (b/L) ×ˢ codes (diff Y) (256*k*L^2)
  let F : Finset G × Finset G → Finset (Finset G) :=
    fun t => (pool Y t.1 t.2 (10*L)).powersetCard b
  have sub : batch Y b k ⊆ X.biUnion F := by
    intro W hw
    obtain ⟨hy,hm,hd⟩ := mem_batch.mp hw
    obtain ⟨B,hB,S,hS,hn,he,hSn,hs,hits⟩ := compress W b k L hk hL hb hb' hm hd
    have hC := mem_codes (hB.trans hy) hn he.le
    have hD := mem_codes (hS.trans (diff_mono hy)) hSn hs
    refine mem_biUnion.mpr ⟨(B,S), mem_product.mpr ⟨hC,hD⟩, mem_powersetCard.mpr ⟨?_,hm⟩⟩
    intro x hx
    exact mem_filter.mpr ⟨hy hx,hits x hx⟩
  have hf : ∀ t ∈ X, (F t).card ≤ (96*k)^b := by
    intro t ht
    obtain ⟨hc,hd⟩ := mem_product.mp ht
    have h := pool_small Y t.1 t.2 b k L hL (code_length hc) (code_length hd)
    have h' := choose_pool _ (32*k) b (Nat.mul_pos (by decide) hk) h
    rw [show 3*(32*k) = 96*k by omega] at h'
    exact h'
  have hx : X.card ≤ Y.card ^ (b / L + 512*k*L^2) := by
    unfold X
    rw [card_product]
    calc
      _ ≤ Y.card ^ (b/L) * (diff Y).card ^ (256*k*L^2) :=
        Nat.mul_le_mul (codes_card _ _) (codes_card _ _)
      _ ≤ Y.card ^ (b/L) * (Y.card ^ 2) ^ (256*k*L^2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((diff_upper Y).trans_eq (pow_two _).symm) _)
      _ = _ := by
        rw [← pow_mul, ← pow_add, show 2*(256*k*L^2) = 512*k*L^2 by ring]
  calc
    _ ≤ (X.biUnion F).card := card_le_card sub
    _ ≤ ∑ t ∈ X, (F t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ X, (96*k)^b := sum_le_sum hf
    _ = X.card * (96*k)^b := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hx

end
end Ramsey.Local
