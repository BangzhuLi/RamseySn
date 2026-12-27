module

public import Ramsey.Tails
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Directed colour exploration by a finite potential argument

Only row injectivity is used, and the diagonal is included. A colour
may occur in several rows but its incidence is capped after refinement.
The potential proof works directly over subsets without stopping times.
-/
namespace Ramsey.Proper

open Finset Ramsey.Sampling
open scoped Classical
noncomputable section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Labels met from the first set to the second. -/
def palette (f : α → α → β) (B V : Finset α) : Finset β :=
  B.biUnion (fun x => V.image (f x))

omit [DecidableEq α] in
theorem mem_palette {f : α → α → β} {B V : Finset α} {g : β} :
    g ∈ palette f B V ↔ ∃ x ∈ B, ∃ y ∈ V, f x y = g := by
  simp [palette]

omit [DecidableEq α] in
theorem palette_size (f : α → α → β) (B V : Finset α) :
    (palette f B V).card ≤ B.card * V.card := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (s := B) (fun x _ => card_image_le (s := V) (f := f x))).trans
    (by simp)

omit [DecidableEq α] in
theorem palette_mono (f : α → α → β) {B V C U : Finset α} (hb : B ⊆ C) (hv : V ⊆ U) :
    palette f B V ⊆ palette f C U := by
  intro g hg
  obtain ⟨x,hx,y,hy,h⟩ := mem_palette.mp hg
  exact mem_palette.mpr ⟨x,hb hx,y,hv hy,h⟩

theorem palette_delete (f : α → α → β) (B V U : Finset α) :
    (palette f B V).card ≤ (palette f B U).card + B.card * (V \ U).card := by
  have h : palette f B V ⊆ palette f B U ∪ palette f B (V \ U) := by
    intro g hg
    obtain ⟨x,hx,y,hy,h⟩ := mem_palette.mp hg
    by_cases h' : y ∈ U
    · exact mem_union_left _ (mem_palette.mpr ⟨x,hx,y,h',h⟩)
    · exact mem_union_right _ (mem_palette.mpr ⟨x,hx,y,mem_sdiff.mpr ⟨hy,h'⟩,h⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (palette_size _ _ _) _))

variable (V : Finset α) (f : α → α → β) (k : ℕ)

structure Balanced : Prop where
  row : ∀ x ∈ V, Set.InjOn (f x) ↑V
  cap : ∀ g, k * #{x ∈ V | g ∈ V.image (f x)} ≤ V.card
  total : (palette f V V).card ≤ 3 * k * V.card

def Rich (B : Finset α) : Prop :=
  B.card * V.card ≤ 2 * (palette f B V).card

def eligible (B : Finset α) : Finset α :=
  V.filter fun y => V.card ≤ 2 * ((V.image (f y)) \ palette f B V).card

variable {V f k}

theorem eligible_many (h : Balanced V f k) (hm : 0 < V.card)
    {B : Finset α} (hb : 32 * B.card < k) :
    8 * (V \ eligible V f B).card ≤ V.card := by
  let Y := V \ eligible V f B
  let D := palette f B V
  have bad (y : α) (hy : y ∈ Y) : V.card ≤ 2 * #(D.filter fun g => g ∈ V.image (f y)) := by
    obtain ⟨hy,hh⟩ := mem_sdiff.mp hy
    have hn : ¬V.card ≤ 2 * ((V.image (f y)) \ D).card :=
      fun hn => hh (mem_filter.mpr ⟨hy,hn⟩)
    have hc := card_sdiff_add_card_inter (V.image (f y)) D
    rw [card_image_of_injOn (h.row y hy), inter_comm,
      show D ∩ V.image (f y) = D.filter (fun g => g ∈ V.image (f y)) by ext; simp] at hc
    omega
  have double : ∑ y ∈ Y, #(D.filter fun g => g ∈ V.image (f y)) =
      ∑ g ∈ D, #(Y.filter fun y => g ∈ V.image (f y)) := by
    simp only [card_filter]
    rw [sum_comm]
  have a : Y.card * V.card ≤ 2 * ∑ g ∈ D, #(Y.filter fun y => g ∈ V.image (f y)) := by
    rw [← double, mul_sum]
    simpa using (sum_le_sum (s := Y) bad)
  have b : k * (∑ g ∈ D, #(Y.filter fun y => g ∈ V.image (f y))) ≤ D.card * V.card := by
    rw [mul_sum]
    have he (g : β) (_ : g ∈ D) :
        k * #(Y.filter fun y => g ∈ V.image (f y)) ≤ V.card :=
      (Nat.mul_le_mul_left _ (card_le_card
        (filter_subset_filter _ (show Y ⊆ V from sdiff_subset)))).trans (h.cap g)
    simpa using sum_le_sum he
  have ak : k * (Y.card * V.card) ≤ 2 * (B.card * V.card * V.card) := by
    refine (Nat.mul_le_mul_left k a).trans ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_right _ (palette_size _ _ _)))
  have ec : k * Y.card ≤ 2 * (B.card * V.card) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc 2] at ak
    exact Nat.le_of_mul_le_mul_right ak hm
  change 8 * Y.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  nlinarith [Nat.mul_le_mul_right V.card (show 16 * B.card ≤ k by omega)]

theorem candidate_many (h : Balanced V f k) (hm : 0 < V.card)
    {B : Finset α} (hb : 32 * B.card < k) (hr : Rich V f B) :
    B.card * V.card ≤ 4 * (palette f B (eligible V f B)).card := by
  have he := Nat.mul_le_mul_left B.card (eligible_many h hm hb)
  have hd := palette_delete f B V (eligible V f B)
  unfold Rich at hr
  nlinarith

theorem add_vertex (hm : 0 < V.card) {B : Finset α} (hr : Rich V f B)
    {y : α} (hy : y ∈ eligible V f B) : y ∉ B ∧ Rich V f (insert y B) := by
  have hv := (mem_filter.mp hy).2
  have hn : y ∉ B := by
    intro h
    have hs : V.image (f y) ⊆ palette f B V :=
      fun _ hg => mem_biUnion.mpr ⟨y,h,hg⟩
    rw [sdiff_eq_empty_iff_subset.mpr hs, card_empty] at hv
    omega
  refine ⟨hn, ?_⟩
  have eq : palette f (insert y B) V = (V.image (f y) \ palette f B V) ∪ palette f B V := by
    rw [sdiff_union_self_eq_union]
    simp [palette]
  unfold Rich at hr ⊢
  rw [eq, card_union_of_disjoint sdiff_disjoint, card_insert_of_notMem hn, Nat.add_mul, one_mul]
  omega

/-- Success means that the closure of the current rows under all sampled
labels contains a rich set above the target size. -/
def Progress (V : Finset α) (f : α → α → β) (k : ℕ) (B : Finset α) (S : Finset β) : Prop :=
  ∀ X ⊆ V, B ⊆ X → (∀ x ∈ X, ∀ y ∈ V, f x y ∈ S → y ∈ X) →
    ∃ T ⊆ X, k ≤ 32*T.card ∧ Rich V f T

def fail (V : Finset α) (f : α → α → β) (k : ℕ) (B : Finset α)
    (U : Finset β) (p : ℝ) : ℝ :=
  ∑ S ∈ U.powerset, if Progress V f k B S then 0 else mass U p S

private theorem split_sum {a : β} {U : Finset β} (ha : a ∉ U) (w : Finset β → ℝ) :
    (∑ S ∈ (insert a U).powerset, w S) =
    ∑ S ∈ U.powerset, (w S + w (insert a S)) := by
  rw [powerset_insert,sum_union,sum_image,sum_add_distrib]
  · intro X hx Y hy e
    have h1 : a ∉ X := fun h => ha ((mem_powerset.mp hx) h)
    have h2 : a ∉ Y := fun h => ha ((mem_powerset.mp hy) h)
    simpa [erase_insert h1,erase_insert h2] using congrArg (fun T : Finset β => T.erase a) e
  · rw [disjoint_left]
    intro S hs ht
    obtain ⟨T,_,rfl⟩ := mem_image.mp ht
    exact ha ((mem_powerset.mp hs) (mem_insert_self _ _))

private theorem split_fail {B : Finset α}
    {U : Finset β} {x y : α} (hx : x ∈ B) (hy : y ∈ V)
    (ha : f x y ∉ U) (k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    fail V f k B (insert (f x y) U) p ≤ (1-p) * fail V f k B U p +
    p * fail V f k (insert y B) U p := by
  unfold fail
  rw [split_sum ha, mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S hS => add_le_add ?_ ?_
  · have hS' : f x y ∉ S := fun h => ha ((mem_powerset.mp hS) h)
    have hU' : f x y ∉ U \ S := fun h => ha (mem_sdiff.mp h).1
    by_cases q : Progress V f k B S
    · simp [q]
    simp only [ite_eq_right q, mass, insert_sdiff_of_notMem _ hS', card_insert_of_notMem hU', pow_succ]
    exact le_of_eq (by ring)
  · have hS' : f x y ∉ S := fun h => ha ((mem_powerset.mp hS) h)
    have hnew : mass (insert (f x y) U) p (insert (f x y) S) = p * mass U p S := by
      unfold mass
      rw [insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem (show f x y ∉ U \ S by
        intro h;exact ha (mem_sdiff.mp h).1),card_insert_of_notMem hS',pow_succ]
      ring
    by_cases q : Progress V f k (insert y B) S
    · have q' : Progress V f k B (insert (f x y) S) := by
        intro X hX hbX hc
        refine q X hX (insert_subset (hc x (hbX hx) y hy (mem_insert_self _ _)) hbX) ?_
        exact fun u hu v hv h => hc u hu v hv (mem_insert_of_mem h)
      simp [q',q]
    rw [ite_eq_right q]
    split
    · exact mul_nonneg hp (mass_nonneg _ hp hp' _)
    · exact hnew.le

private theorem one_step {a b c p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (h : a ≤ (1-p)*b + p*c) (h1 : q*(1-p/2)*b ≤ 1)
    (h2 : 2*q*(1-p/2)*c ≤ 1) : q*a ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-p/2 by linarith)
  calc
    _ ≤ (1 - p/2) * (q * ((1-p)*b + p*c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hq) (by linarith)
    _ = (1-p)*(q*(1-p/2)*b) + (p/2)*(2*q*(1-p/2)*c) := by ring
    _ ≤ (1-p)*1 + (p/2)*1 := add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
      (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ = _ := by ring

/-- The induction budget is a function of the number of revealed labels
and of successful additions. It pays for failure at any stopping size. -/
theorem exploration (h : Balanced V f k) (hm : 0 < V.card)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hpV : 64 ≤ p * V.card)
    (U : Finset β) (hu : U ⊆ palette f V V)
    (B : Finset α) (hb : B ⊆ V) (hb0 : 0 < B.card) (hr : Rich V f B) :
    2^(B.card+5) * (1-p/2)^((palette f V V).card - U.card) * fail V f k B U p ≤ 1 := by
  induction U using Finset.strongInductionOn generalizing B with
  | _ U ih =>
    by_cases hdone : k ≤ 32*B.card
    · have hs : ∀ S : Finset β, Progress V f k B S :=
        fun _ _ _ hbX _ => ⟨B,hbX,hdone,hr⟩
      simp [fail, hs]
    by_cases hc : ∃ a ∈ U, a ∈ palette f B (eligible V f B)
    · obtain ⟨a,ha,hc⟩ := hc
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_palette.mp hc
      obtain ⟨hn,hr'⟩ := add_vertex hm hr hy
      have hyV := (mem_filter.mp hy).1
      have iht := ih (U.erase (f x y)) (erase_ssubset ha) ((erase_subset _ _).trans hu)
      have i₁ := iht B hb hb0 hr
      have i₂ := iht (insert y B) (insert_subset hyV hb)
        (by rw [card_insert_of_notMem hn]; omega) hr'
      have heu : (palette f V V).card - (U.erase (f x y)).card =
          ((palette f V V).card - U.card) + 1 := by
        rw [card_erase_of_mem ha]
        have := card_le_card hu
        have := card_pos.mpr ⟨_,ha⟩
        omega
      rw [heu, pow_succ (1-p/2), ← mul_assoc] at i₁
      rw [heu, pow_succ (1-p/2), ← mul_assoc, card_insert_of_notMem hn,
        show B.card+1+5 = B.card+5+1 by omega, pow_succ] at i₂
      have hsplit := split_fail hx hyV (notMem_erase (f x y) U) k hp hp'
      rw [insert_erase ha] at hsplit
      exact one_step hp hp' (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg
        (show 0 ≤ 1 - p/2 by linarith) _)) hsplit i₁ (by linarith [i₂])
    · have hsub : palette f B (eligible V f B) ⊆ palette f V V \ U := by
        intro g hg
        exact mem_sdiff.mpr ⟨palette_mono f hb (filter_subset _ _) hg,
          fun h' => hc ⟨g,h',hg⟩⟩
      have hcand := (candidate_many h hm (lt_of_not_ge hdone) hr).trans
        (Nat.mul_le_mul_left _ (card_le_card hsub))
      rw [card_sdiff_of_subset hu] at hcand
      have hnum : 3 * ((↑(B.card+5) : ℝ) + ↑(0:ℕ) + 2) ≤
          2 * p * ↑((palette f V V).card - U.card) := by
        have hq : (1:ℝ) ≤ B.card := by exact_mod_cast hb0
        have hi : (B.card:ℝ) * V.card ≤
            4 * ↑((palette f V V).card - U.card : ℕ) := by exact_mod_cast hcand
        push_cast
        linarith [mul_le_mul_of_nonneg_left hi hp,
          mul_le_mul_of_nonneg_left hpV (Nat.cast_nonneg B.card)]
      have hd := lower_dyadic _ _ _ p hp' hnum
      have hf : fail V f k B U p ≤ 1 := by
        unfold fail
        apply le_trans _ (mass_sum U p).le
        apply sum_le_sum
        intro S _
        split
        · exact mass_nonneg _ hp hp' _
        · exact le_rfl
      have hnn : (0:ℝ) ≤ 2^(B.card+5) * (1-p/2)^((palette f V V).card - U.card) :=
        mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith) _)
      exact (mul_le_of_le_one_right hnn hf).trans (hd.trans (by norm_num))

/-- A single small set of labels works for a large fraction of all roots.
The searches need not be probabilistically independent. -/
theorem many_roots (h : Balanced V f k) (hm : 64 ≤ V.card) (hk : 1 ≤ k) :
    ∃ S ⊆ palette f V V, S.card ≤ 400*k ∧
      ∃ G ⊆ V, 8*(V \ G).card ≤ V.card ∧ ∀ x ∈ G, Progress V f k {x} S := by
  let p := 64 / (V.card : ℝ)
  let U := palette f V V
  have hm' : (64:ℝ) ≤ V.card := by exact_mod_cast hm
  have hp0 : (0:ℝ) < V.card := by linarith
  have hp : 0 ≤ p := div_nonneg (by norm_num) hp0.le
  have hp' : p ≤ 1 := (div_le_one hp0).mpr hm'
  have hpV : p * V.card = 64 := div_mul_cancel₀ _ hp0.ne'
  have hfail (x : α) (hx : x ∈ V) : 64 * fail V f k {x} U p ≤ 1 := by
    have hrich : Rich V f {x} := by
      unfold Rich
      simp only [palette,singleton_biUnion,card_singleton,one_mul,card_image_of_injOn (h.row x hx)]
      omega
    have h := exploration h (by omega) hp hp' hpV.ge U Subset.rfl {x}
      (singleton_subset_iff.mpr hx) (by simp) hrich
    unfold U at h ⊢
    norm_num at h ⊢
    exact h
  let big (S : Finset β) := if 400*k ≤ S.card then mass U p S else 0
  have hcap : ∑ S ∈ U.powerset, big S ≤ 1/4 := by
    refine (upper_tail U hp hp' (400*k)).trans (upper_quarter _ _ p hp ?_)
    have hi : (U.card:ℝ) ≤ 3 * k * V.card := by exact_mod_cast h.total
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith [mul_le_mul_of_nonneg_left hi hp,
      congrArg (fun t : ℝ => (k:ℝ) * t) hpV]
  by_contra hn
  let bad (x : α) (S : Finset β) :=
    if Progress V f k {x} S then 0 else mass U p S
  have bound (S : Finset β) (hS : S ∈ U.powerset) :
      V.card * mass U p S ≤ V.card * big S + 8 * ∑ x ∈ V, bad x S := by
    have h0 := mass_nonneg U hp hp' S
    by_cases hc : 400*k ≤ S.card
    · rw [show big S = mass U p S from ite_eq_left hc]
      refine le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg ?_))
      intro x _
      unfold bad
      split <;> first | exact h0 | exact le_rfl
    let good := V.filter fun x => Progress V f k {x} S
    have hbad : V.card ≤ 8 * (V \ good).card := by
      by_contra hg
      exact hn ⟨S,mem_powerset.mp hS,by omega,good,filter_subset _ _,by omega,
        fun _ hv => (mem_filter.mp hv).2⟩
    have hs : ∑ x ∈ V, bad x S = ((V \ good).card : ℝ) * mass U p S := by
      have eq : V \ good = V.filter (fun x => ¬ Progress V f k {x} S) := by
        ext x
        by_cases hx : x ∈ V <;> simp [good,hx]
      rw [eq, ← nsmul_eq_mul, ← sum_const, sum_filter]
      apply sum_congr rfl
      intro x _
      unfold bad
      rw [ite_not]
    rw [show big S = 0 from ite_eq_right hc, mul_zero,zero_add,hs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) h0
  have H := sum_le_sum bound
  rw [← mul_sum, mass_sum,mul_one,sum_add_distrib,← mul_sum,← mul_sum, sum_comm
    (s := U.powerset) (t := V)] at H
  have H' := sum_le_sum hfail
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at H'
  change (V.card:ℝ) ≤ V.card * (∑ S ∈ U.powerset, big S) +
    8 * ∑ x ∈ V, fail V f k {x} U p at H
  linarith [mul_le_mul_of_nonneg_left hcap hp0.le]

end
end Ramsey.Proper
