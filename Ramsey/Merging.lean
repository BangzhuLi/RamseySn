module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Group.Action.Basic

@[expose] public section

/-!
# Simultaneous merging of high-multiplicity fibres

Fix one input letter and one size band. The vertices are block indices and
each allowed label supplies a directed edge relation on those indices.
Components use the undirected closure. A point in a fibre has a block
index, and several points may have the same index.

The hypothesis in `synchronized_merging` concerns the density of labels that
cross each nonempty cut of mass at most half. The conclusion is *one* short
list working for every fibre in the band. No independence assumption on
different cuts is needed. The proof uses a deterministic hitting lemma.
-/

namespace Ramsey.Merging

open Finset
open scoped Classical
set_option autoImplicit false

section Hitting

variable {α β : Type*}

/-- Double counting gives a label hitting a fraction at least `1 / D`. -/
theorem greedy_step (X : Finset α) (S : Finset β) (hit : α → β → Prop)
    (D : ℕ) (hS : S.Nonempty)
    (hd : ∀ x ∈ X, S.card ≤ D * (S.filter (hit x)).card) :
    ∃ s ∈ S, X.card ≤ D * (X.filter fun x => hit x s).card := by
  have hcount : (∑ x ∈ X, (S.filter (hit x)).card) =
      ∑ s ∈ S, (X.filter fun x => hit x s).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  apply exists_le_of_sum_le hS
  have h := sum_le_sum hd
  rw [← mul_sum, hcount, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm S.card, ← mul_sum]
  exact h

/-- Requirements not yet hit. Labels in a list may repeat. -/
noncomputable def missed (X : Finset α) (hit : α → β → Prop) (L : List β) : Finset α :=
  X.filter (fun x => ∀ s ∈ L, ¬hit x s)

private theorem missed_cons (X : Finset α) (hit : α → β → Prop) (s : β) (L : List β) :
    missed X hit (s :: L) = missed (X.filter fun x => ¬ hit x s) hit L := by
  ext x
  simp [missed, and_assoc]

private theorem missed_append (X : Finset α) (hit : α → β → Prop) (L R : List β) :
    missed X hit (L ++ R) = missed (missed X hit L) hit R := by
  ext x
  simp [missed, or_imp, forall_and, and_assoc]

/-- The elementary linear estimate suffices to halve the population in D draws. -/
private theorem linear_cover (X : Finset α) (S : Finset β) (hit : α → β → Prop)
    (D : ℕ) (hS : S.Nonempty) (hd : ∀ x ∈ X, S.card ≤ D * (S.filter (hit x)).card)
    (k : ℕ) :
    ∃ L : List β, L.length = k ∧ (∀ s ∈ L, s ∈ S) ∧
      (D+k) * (missed X hit L).card ≤ D * X.card := by
  induction k generalizing X with
  | zero => exact ⟨[], rfl, by simp, by simp [missed]⟩
  | succ k ih =>
    obtain ⟨s, hs, hg⟩ := greedy_step X S hit D hS hd
    let Y := X.filter fun x => ¬hit x s
    have he := card_filter_add_card_filter_not (s := X) (fun x => hit x s)
    change (X.filter fun x => hit x s).card + Y.card = X.card at he
    obtain ⟨L, hL, hv, h⟩ := ih Y (fun x hx => hd x (mem_filter.mp hx).1)
    refine ⟨s :: L, by simp [hL], by simp [hs]; exact hv, ?_⟩
    rw [missed_cons, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
    have hc : (missed Y hit L).card ≤ X.card :=
      card_le_card (Finset.Subset.trans (filter_subset _ _) (filter_subset _ _))
    apply Nat.le_trans (Nat.add_le_add h (Nat.le_trans hc hg))
    rw [← Nat.mul_add, Nat.add_comm Y.card, he]

/-- Every D draws can remove half of the remaining requirements. -/
theorem block_cover (X : Finset α) (S : Finset β) (hit : α → β → Prop)
    (D : ℕ) (hD : 0 < D) (hS : S.Nonempty)
    (hd : ∀ x ∈ X, S.card ≤ D * (S.filter (hit x)).card) (k : ℕ) :
    ∃ L : List β, L.length = D*k ∧ (∀ s ∈ L, s ∈ S) ∧
      2^k * (missed X hit L).card ≤ X.card := by
  induction k generalizing X with
  | zero => exact ⟨[], by simp, by simp, by simp [missed]⟩
  | succ k ih =>
    obtain ⟨L, hL, hv, hl⟩ := linear_cover X S hit D hS hd D
    have hhalf : 2 * (missed X hit L).card ≤ X.card := by
      apply Nat.le_of_mul_le_mul_left _ hD
      rw [← Nat.mul_assoc, Nat.mul_two]
      exact hl
    obtain ⟨R, hR, hw, hr⟩ := ih (missed X hit L) (fun x hx => hd x (mem_filter.mp hx).1)
    refine ⟨L ++ R, by simp [hL, hR, Nat.mul_succ, Nat.add_comm], ?_, ?_⟩
    · intro s hs
      exact (List.mem_append.mp hs).elim (hv s) (hw s)
    · rw [missed_append, pow_succ', Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hr) hhalf

/-- A common list of at most Dk labels hits fewer than 2^k requirements.
The empty case does not require a single available label. -/
theorem cover_all (X : Finset α) (S : Finset β) (hit : α → β → Prop)
    (D : ℕ) (hD : 0 < D)
    (hd : ∀ x ∈ X, S.Nonempty ∧ S.card ≤ D * (S.filter (hit x)).card)
    (k : ℕ) (hk : X.card < 2^k) :
    ∃ L : List β, L.length ≤ D*k ∧ (∀ s ∈ L, s ∈ S) ∧
      ∀ x ∈ X, ∃ s ∈ L, hit x s := by
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX
    obtain ⟨L, hL, hv, h⟩ :=
      block_cover X S hit D hD (hd x hx).1 (fun a ha => (hd a ha).2) k
    refine ⟨L, hL.le, hv, ?_⟩
    intro a ha
    by_contra hnot
    have hm : a ∈ missed X hit L :=
      mem_filter.mpr ⟨ha, fun s hs hu => hnot ⟨s, hs, hu⟩⟩
    have hp : 1 ≤ (missed X hit L).card := card_pos.mpr ⟨a, hm⟩
    have hq := Nat.le_trans (Nat.mul_le_mul_left (2^k) hp) h
    rw [Nat.mul_one] at hq
    exact Nat.not_le.mpr hk hq
  · exact ⟨[], by simp, by simp, fun x hx => (hX ⟨x, hx⟩).elim⟩

end Hitting

/-- A coarsening in which each old class meets another old class
has at most half as many classes on the given finite set. -/
theorem halving {P U V : Type*} [DecidableEq U] [DecidableEq V]
    (F : Finset P) (f : P → U) (g : P → V)
    (coarse : ∀ a ∈ F, ∀ b ∈ F, f a = f b → g a = g b)
    (join : ∀ a ∈ F, ∃ b ∈ F, f a ≠ f b ∧ g a = g b) :
    2 * (F.image g).card ≤ (F.image f).card := by
  let R := F.image fun a => (f a, g a)
  have hR : R.card ≤ (F.image f).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ ha
    · intro z hz w hw h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
      exact Prod.ext h (coarse a ha b hb h)
  have hmap : (R : Set (U × V)).MapsTo Prod.snd (F.image g) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ ha
  apply le_trans _ hR
  have ht : 2 * (F.image g).card = ∑ _ ∈ F.image g, (2 : ℕ) := by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  rw [card_eq_sum_card_fiberwise hmap, ht]
  apply sum_le_sum
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  obtain ⟨b, hb, hn, he⟩ := join a ha
  exact one_lt_card.mpr ⟨(f a, g a), mem_filter.mpr ⟨mem_image_of_mem _ ha, rfl⟩,
    (f b, g b), mem_filter.mpr ⟨mem_image_of_mem _ hb, he.symm⟩,
    fun e => hn (congrArg Prod.fst e)⟩

section Graph

variable {ι Λ P Y : Type*} [Fintype ι]

/-- A directed edge witnessed by at least one label on the list. -/
def edge (E : Λ → ι → ι → Prop) (L : List Λ) (i j : ι) : Prop :=
  ∃ l ∈ L, E l i j

/-- The connected component in the undirected graph of the list. -/
noncomputable def component (E : Λ → ι → ι → Prop) (L : List Λ) (i : ι) : Finset ι :=
  univ.filter (Relation.EqvGen (edge E L) i)

theorem mem_component (E : Λ → ι → ι → Prop) (L : List Λ) (i j : ι) :
    j ∈ component E L i ↔ Relation.EqvGen (edge E L) i j := by
  simp [component]

theorem component_self (E : Λ → ι → ι → Prop) (L : List Λ) (i : ι) :
    i ∈ component E L i :=
  (mem_component E L i i).mpr (.refl _)

theorem component_eq (E : Λ → ι → ι → Prop) (L : List Λ) (i j : ι) :
    component E L i = component E L j ↔ j ∈ component E L i := by
  constructor
  · intro h
    rw [h]
    exact component_self _ _ _
  · intro h
    have hij := (mem_component E L i j).mp h
    ext v
    rw [mem_component, mem_component]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ hij) h, fun h => .trans _ _ _ hij h⟩

theorem component_mono (E : Λ → ι → ι → Prop) (L R : List Λ) (i : ι) :
    component E L i ⊆ component E (L ++ R) i := by
  intro j hj
  rw [mem_component] at hj ⊢
  have h : edge E L ≤ edge E (L ++ R) := by
    rintro u v ⟨l, hl, he⟩
    exact ⟨l, List.mem_append.mpr (Or.inl hl), he⟩
  exact Relation.EqvGen.mono h i j hj

/-- A fibre is counted with point multiplicities on the blocks. -/
noncomputable def part (A : Finset P) (b : P → ι) (J : Finset ι) : Finset P :=
  A.filter fun a => b a ∈ J

/-- A label provides a genuine crossing edge with both endpoints represented in A. -/
def crosses (E : Λ → ι → ι → Prop) (A : Finset P) (b : P → ι)
    (J : Finset ι) (l : Λ) : Prop :=
  ∃ a ∈ A, ∃ c ∈ A, b a ∈ J ∧ b c ∉ J ∧ E l (b a) (b c)

/-- Every occupied cut of mass at most half sees at least a 1/D fraction
of the available labels. Nonemptiness is required only for an actual cut. -/
def DenseCuts (E : Λ → ι → ι → Prop) (A : Finset P) (b : P → ι)
    (S : Finset Λ) (D : ℕ) : Prop :=
  ∀ J : Finset ι, (part A b J).Nonempty → 2 * (part A b J).card ≤ A.card →
    S.Nonempty ∧ S.card ≤ D * (S.filter (crosses E A b J)).card

/-- A component carries a strict majority of the points. -/
def Solved (E : Λ → ι → ι → Prop) (A : Finset P) (b : P → ι) (L : List Λ) : Prop :=
  ∃ i, A.card < 2 * (part A b (component E L i)).card

theorem solved_mono (E : Λ → ι → ι → Prop) (A : Finset P) (b : P → ι)
    (L R : List Λ) (h : Solved E A b L) : Solved E A b (L ++ R) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, hi.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  obtain ⟨ha, hj⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha, component_mono E L R i hj⟩

/-- Components meeting the fibre. The vertices need not themselves be points. -/
noncomputable def active (E : Λ → ι → ι → Prop) (A : Finset P)
    (b : P → ι) (L : List Λ) : Finset (Finset ι) :=
  A.image fun a => component E L (b a)

theorem active_card_le (E : Λ → ι → ι → Prop) (A : Finset P)
    (b : P → ι) (L : List Λ) : (active E A b L).card ≤ Fintype.card ι := by
  have h : active E A b L ⊆ univ.image (component E L) := by
    intro J hJ
    obtain ⟨a, _, rfl⟩ := mem_image.mp hJ
    exact mem_image_of_mem _ (mem_univ _)
  exact (card_le_card h).trans (card_image_le.trans card_univ.le)

/-- For a nonempty fibre, one active component suffices. -/
theorem solved_of_one (E : Λ → ι → ι → Prop) (A : Finset P)
    (b : P → ι) (L : List Λ) (ha : A.Nonempty) (hone : (active E A b L).card ≤ 1) :
    Solved E A b L := by
  obtain ⟨a, ha'⟩ := ha
  have h : A ⊆ part A b (component E L (b a)) := by
    intro c hc
    apply mem_filter.mpr
    refine ⟨hc, (component_eq _ _ _ _).mp ?_⟩
    exact card_le_one.mp hone _ (mem_image_of_mem _ ha') _ (mem_image_of_mem _ hc)
  refine ⟨b a, ?_⟩
  have hp : 0 < A.card := card_pos.mpr ⟨a, ha'⟩
  have hs := card_le_card h
  omega

/-- Hitting every current occupied component halves the number of active
components. The two points witnessing a crossing need not include a preselected
point of that component. -/
theorem active_halving (E : Λ → ι → ι → Prop) (A : Finset P)
    (b : P → ι) (L R : List Λ)
    (hh : ∀ i, (part A b (component E L i)).Nonempty →
      ∃ l ∈ R, crosses E A b (component E L i) l) :
    2 * (active E A b (L ++ R)).card ≤ (active E A b L).card := by
  apply halving A (fun a => component E L (b a)) (fun a => component E (L ++ R) (b a))
  · intro a _ c _ h
    exact (component_eq _ _ _ _).mpr (component_mono E L R _ ((component_eq _ _ _ _).mp h))
  · intro a ha
    obtain ⟨l, hl, v, _, c, hc, hv, ho, he⟩ :=
      hh (b a) ⟨a, mem_filter.mpr ⟨ha, component_self E L _⟩⟩
    refine ⟨c, hc, fun h => ho ((component_eq _ _ _ _).mp h), ?_⟩
    have h1 := (component_eq E (L ++ R) (b a) (b v)).mpr (component_mono E L R _ hv)
    rw [h1, component_eq, mem_component]
    exact .rel _ _ ⟨l, List.mem_append.mpr (Or.inr hl), he⟩


/-- One list of Dk labels simultaneously halves the active-component count for
every unresolved fibre. The requirements may repeat a component once per
vertex. There are still at most `ys.card * Fintype.card ι` of them. -/
theorem merging_step (E : Λ → ι → ι → Prop) (ys : Finset Y) (F : Y → Finset P)
    (b : P → ι) (S : Finset Λ) (D k : ℕ)
    (hD : 0 < D) (hk : ys.card * Fintype.card ι < 2 ^ k)
    (hd : ∀ y ∈ ys, DenseCuts E (F y) b S D) (L : List Λ) :
    ∃ R : List Λ, R.length ≤ D * k ∧ (∀ l ∈ R, l ∈ S) ∧
      ∀ y ∈ ys, ¬Solved E (F y) b L →
        2 * (active E (F y) b (L ++ R)).card ≤ (active E (F y) b L).card := by
  let X := (ys ×ˢ (univ : Finset ι)).filter fun z =>
    ¬Solved E (F z.1) b L ∧ (part (F z.1) b (component E L z.2)).Nonempty
  let hit := fun z : Y × ι => crosses E (F z.1) b (component E L z.2)
  have hX : X.card < 2 ^ k := by
    apply lt_of_le_of_lt (card_filter_le _ _)
    rw [card_product, card_univ]
    exact hk
  have hden : ∀ z ∈ X, S.Nonempty ∧ S.card ≤ D * (S.filter (hit z)).card := by
    intro z hz
    obtain ⟨hz, hn, hp⟩ := mem_filter.mp hz
    exact hd _ (mem_product.mp hz).1 _ hp (le_of_not_gt fun h => hn ⟨z.2, h⟩)
  obtain ⟨R, hR, hl, hc⟩ := cover_all X S hit D hD hden k hX
  refine ⟨R, hR, hl, ?_⟩
  intro y hy hn
  apply active_halving
  intro i hi
  exact hc (y, i) (mem_filter.mpr ⟨mem_product.mpr ⟨hy, mem_univ _⟩, hn, hi⟩)

/-- After r stages, a fibre which still lacks a strict majority can meet
at most `|ι| / 2^r` components. -/
theorem iterate_merging (E : Λ → ι → ι → Prop) (ys : Finset Y) (F : Y → Finset P)
    (b : P → ι) (S : Finset Λ) (D k r : ℕ)
    (hD : 0 < D) (hk : ys.card * Fintype.card ι < 2 ^ k)
    (hd : ∀ y ∈ ys, DenseCuts E (F y) b S D) :
    ∃ L : List Λ, L.length ≤ D * k * r ∧ (∀ l ∈ L, l ∈ S) ∧
      ∀ y ∈ ys, ¬Solved E (F y) b L →
        2 ^ r * (active E (F y) b L).card ≤ Fintype.card ι := by
  induction r with
  | zero =>
    refine ⟨[], by simp, by simp, ?_⟩
    intro y _ _
    simpa using active_card_le E (F y) b []
  | succ r ih =>
    obtain ⟨L, hL, hl, hu⟩ := ih
    obtain ⟨R, hR, hv, hh⟩ := merging_step E ys F b S D k hD hk hd L
    refine ⟨L ++ R, ?_, ?_, ?_⟩
    · rw [List.length_append, Nat.mul_succ]
      exact Nat.add_le_add hL hR
    · intro l h
      exact (List.mem_append.mp h).elim (hl l) (hv l)
    · intro y hy hn
      have hn' : ¬Solved E (F y) b L := fun h => hn (solved_mono E (F y) b L R h)
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (hh y hy hn')).trans (hu y hy hn')

/-- Simultaneous strict majorities in one common graph. Take D to be the
ceiling of the reciprocal cut density, k strictly above log₂ of the number
of fibre-index pairs and r at least log₂ of the number of indices. -/
theorem synchronized_merging (E : Λ → ι → ι → Prop) (ys : Finset Y)
    (F : Y → Finset P) (b : P → ι) (S : Finset Λ) (D k r : ℕ)
    (hD : 0 < D) (hk : ys.card * Fintype.card ι < 2 ^ k)
    (hr : Fintype.card ι ≤ 2 ^ r) (hne : ∀ y ∈ ys, (F y).Nonempty)
    (hd : ∀ y ∈ ys, DenseCuts E (F y) b S D) :
    ∃ L : List Λ, L.length ≤ D * k * r ∧ (∀ l ∈ L, l ∈ S) ∧
      ∀ y ∈ ys, Solved E (F y) b L := by
  obtain ⟨L, hL, hl, hu⟩ := iterate_merging E ys F b S D k r hD hk hd
  refine ⟨L, hL, hl, ?_⟩
  intro y hy
  by_contra hn
  apply hn
  apply solved_of_one E (F y) b L (hne y hy)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ r from Nat.pow_pos (by decide))
  rw [Nat.mul_one]
  exact (hu y hy hn).trans hr

end Graph

section Samples

variable {ι Λ G X : Type*} [Fintype ι] [Group G] [MulAction G X]

/-- A sampled difference crossing from the occupied side of J to the other side. -/
def cutDifference (A : Finset G) (b : G → ι) (J : Finset ι) (t : G) : Prop :=
  ∃ a ∈ A, ∃ c ∈ A, b a ∈ J ∧ b c ∉ J ∧ t = a⁻¹ * c

omit [Fintype ι] in
/-- If a fibre maps x to a common output then every cut difference fixes x.
The identity uses the order a⁻¹c in the possibly noncommutative group. -/
theorem cut_fixes (A : Finset G) (b : G → ι) (J : Finset ι) (t : G) (x y : X)
    (hf : ∀ a ∈ A, a • x = y) (ht : cutDifference A b J t) : t • x = x := by
  obtain ⟨a, ha, c, hc, _, _, rfl⟩ := ht
  rw [mul_smul, hf c hc, ← hf a ha, inv_smul_smul]

/-- Exact conversion of the sample and band bounds into a reciprocal density.
Here u is the numerator in p = u/m, w is the fibre mass and c the cut count. -/
theorem cut_density (d u m j h w c D : ℕ)
    (hu : 0 < u) (hh : 0 < h) (hw : h ≤ w)
    (hs : d ≤ 10 * j * u) (hc : u * w ≤ 4 * m * c) (hD : 40 * j * m ≤ D * h) :
    0 < c ∧ d ≤ D * c := by
  have hc' : 0 < 4 * m * c := (Nat.mul_pos hu (hh.trans_le hw)).trans_le hc
  have hpc : 0 < c := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hc'
    exact Nat.lt_irrefl 0 hc'
  refine ⟨hpc, Nat.le_of_mul_le_mul_right ?_ hh⟩
  calc
    d * h ≤ (10 * j * u) * w := Nat.mul_le_mul hs hw
    _ = 10 * j * (u * w) := by ac_rfl
    _ ≤ 10 * j * (4 * m * c) := Nat.mul_le_mul_left _ hc
    _ = 40 * j * m * c := by
      rw [show (40 : ℕ) = 10 * 4 by decide]
      ac_rfl
    _ ≤ D * h * c := Nat.mul_le_mul_right _ hD
    _ = D * c * h := by ac_rfl

/-- One common list for a size band of fibres of a group action.

The hypothesis `hcut` is precisely the lower bound p|F_y|/4 on sampled
differences crossing each eligible cut, written without division.
The table only needs an edge at the correct pair of block indices.
In particular, the stored representatives need not belong to this fibre.
The chosen list uses only labels fixing x, even if the sample contains
other labels. -/
theorem sampled_merging (E : Λ → ι → ι → Prop) (ys : Finset X)
    (F : X → Finset G) (b : G → ι) (S : Finset Λ) (g : Λ → G) (x : X)
    (u m j h D k r : ℕ) (hu : 0 < u) (hh : 0 < h) (hD : 0 < D)
    (hratio : 40 * j * m ≤ D * h) (hk : ys.card * Fintype.card ι < 2 ^ k)
    (hr : Fintype.card ι ≤ 2 ^ r) (hs : S.card ≤ 10 * j * u)
    (hw : ∀ y ∈ ys, h ≤ (F y).card)
    (hf : ∀ y ∈ ys, ∀ a ∈ F y, a • x = y)
    (hedge : ∀ y ∈ ys, ∀ a ∈ F y, ∀ c ∈ F y, ∀ l ∈ S,
      g l = a⁻¹ * c → E l (b a) (b c))
    (hcut : ∀ y ∈ ys, ∀ J : Finset ι, (part (F y) b J).Nonempty →
      2 * (part (F y) b J).card ≤ (F y).card →
      u * (F y).card ≤ 4 * m * (S.filter fun l => cutDifference (F y) b J (g l)).card) :
    ∃ L : List Λ, L.length ≤ D * k * r ∧ (∀ l ∈ L, l ∈ S ∧ g l • x = x) ∧
      ∀ y ∈ ys, Solved E (F y) b L := by
  let T := S.filter fun l => g l • x = x
  have hden : ∀ y ∈ ys, DenseCuts E (F y) b T D := by
    intro y hy J ha hb
    let C := S.filter fun l => cutDifference (F y) b J (g l)
    have hsub : C ⊆ T.filter (crosses E (F y) b J) := by
      intro l hl
      obtain ⟨hl, hcross⟩ := mem_filter.mp hl
      have hx := cut_fixes (F y) b J (g l) x y (hf y hy) hcross
      obtain ⟨a, ha', c, hc, hi, ho, he⟩ := hcross
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl, hx⟩,
        a, ha', c, hc, hi, ho, hedge y hy a ha' c hc l hl he⟩
    obtain ⟨hp, hd⟩ :=
      cut_density S.card u m j h (F y).card C.card D hu hh (hw _ hy) hs (hcut y hy J ha hb) hratio
    obtain ⟨l, hl⟩ := card_pos.mp hp
    exact ⟨⟨l, (mem_filter.mp (hsub hl)).1⟩,
      (card_filter_le _ _).trans (hd.trans (Nat.mul_le_mul_left _ (card_le_card hsub)))⟩
  obtain ⟨L, hL, hl, hall⟩ := synchronized_merging E ys F b T D k r hD hk hr
    (fun y hy => card_pos.mp (hh.trans_le (hw _ hy))) hden
  exact ⟨L, hL, fun l hmem => mem_filter.mp (hl l hmem), hall⟩


omit [Fintype ι] in
/-- A nonempty cut of mass at most half has at least half a fibre's worth
of distinct oriented differences. Fixing the first endpoint is enough. -/
theorem cut_candidate_count (A U : Finset G) (b : G → ι) (J : Finset ι)
    (hU : ∀ a ∈ A, ∀ c ∈ A, a⁻¹ * c ∈ U)
    (hp : (part A b J).Nonempty) (hm : 2 * (part A b J).card ≤ A.card) :
    A.card ≤ 2 * (U.filter (cutDifference A b J)).card := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨ha, hj⟩ := mem_filter.mp ha
  let C := A.filter fun c => b c ∉ J
  have hC : C.card ≤ (U.filter (cutDifference A b J)).card := by
    apply card_le_card_of_injOn (fun c => a⁻¹ * c)
    · intro c hc
      obtain ⟨hc, ho⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨hU a ha c hc, a, ha, c, hc, hj, ho, rfl⟩
    · intro c _ d _ he
      exact mul_left_cancel he
  have hpart := card_filter_add_card_filter_not (s := A) (fun c => b c ∈ J)
  change (part A b J).card + C.card = A.card at hpart
  omega

/-- Left translation by a fixed inverse preserves all row candidates.
This covers the majority side of a high fibre and a low-weight input block. -/
theorem row_candidate_count (A U : Finset G) (a : G)
    (hU : ∀ c ∈ A, a⁻¹ * c ∈ U) :
    (U.filter fun g => a * g ∈ A).card = A.card := by
  apply le_antisymm
  · apply card_le_card_of_injOn (fun g => a * g)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => mul_left_cancel h
  · apply card_le_card_of_injOn (fun c => a⁻¹ * c)
    · intro c hc
      exact mem_filter.mpr ⟨hU c hc, by simpa using hc⟩
    · exact fun _ _ _ _ h => mul_left_cancel h

omit [Group G] [MulAction G X] in
/-- Passing from fibre weights to the number of demands costs one logarithm.
Here `m ≤ h * B^7` is the lower cutoff on the band. -/
theorem band_log_bound (ys : Finset X) (F : X → Finset G)
    (h m B r : ℕ) (hh : 0 < h) (hm : m ≤ h * B ^ 7)
    (hw : ∀ y ∈ ys, h ≤ (F y).card) (hsum : (∑ y ∈ ys, (F y).card) ≤ m)
    (hs : Fintype.card ι ≤ B) (hr : B ≤ 2 ^ r) :
    ys.card * Fintype.card ι < 2 ^ (8 * r + 1) := by
  have hy : ys.card ≤ B ^ 7 := by
    have ht := (sum_le_sum hw).trans (hsum.trans hm)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at ht
    exact Nat.le_of_mul_le_mul_left ht hh
  calc
    ys.card * Fintype.card ι ≤ B ^ 7 * B := Nat.mul_le_mul hy hs
    _ = B ^ 8 := (pow_succ B 7).symm
    _ ≤ (2 ^ r) ^ 8 := Nat.pow_le_pow_left hr _
    _ = 2 ^ (8 * r) := by rw [← pow_mul, Nat.mul_comm r 8]
    _ < 2 ^ (8 * r + 1) := by
      rw [pow_succ]
      have : 0 < (2 : ℕ) ^ (8 * r) := Nat.pow_pos (by decide)
      omega

/-- Taking D to be one more than the integer quotient gives both required
inequalities, including the exact division case. -/
theorem reciprocal_bound (h m j : ℕ) (hh : 0 < h) (hm : h ≤ m) (hj : 0 < j) :
    let D := 40 * j * m / h + 1
    40 * j * m ≤ D * h ∧ D * h ≤ 41 * j * m := by
  dsimp only
  have hq := Nat.div_add_mod (40 * j * m) h
  have hr := Nat.mod_lt (40 * j * m) hh
  have hle : h ≤ j * m := hm.trans (Nat.le_mul_of_pos_left m hj)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (_ / h) h,
    show 41 * j * m = 40 * j * m + j * m by rw [Nat.succ_mul 40 j, Nat.add_mul]]
  omega


/-- Explicit band cost specialized to a denominator h. Across fewer than 2h
threshold messages this gives a total list length at most
82 j m (8r + 1) r, before charging the bit width of a label. -/
theorem band_merging (E : Λ → ι → ι → Prop) (ys : Finset X)
    (F : X → Finset G) (b : G → ι) (S : Finset Λ) (g : Λ → G) (x : X)
    (u m j h B r : ℕ) (hu : 0 < u) (hh : 0 < h) (hj : 0 < j)
    (hm : h ≤ m) (hcutoff : m ≤ h * B ^ 7)
    (hblocks : Fintype.card ι ≤ B) (hr : B ≤ 2 ^ r) (hs : S.card ≤ 10 * j * u)
    (hw : ∀ y ∈ ys, h ≤ (F y).card) (hsum : (∑ y ∈ ys, (F y).card) ≤ m)
    (hf : ∀ y ∈ ys, ∀ a ∈ F y, a • x = y)
    (hedge : ∀ y ∈ ys, ∀ a ∈ F y, ∀ c ∈ F y, ∀ l ∈ S,
      g l = a⁻¹ * c → E l (b a) (b c))
    (hcut : ∀ y ∈ ys, ∀ J : Finset ι, (part (F y) b J).Nonempty →
      2 * (part (F y) b J).card ≤ (F y).card →
      u * (F y).card ≤ 4 * m * (S.filter fun l => cutDifference (F y) b J (g l)).card) :
    ∃ L : List Λ, 2 * h * L.length ≤ 82 * j * m * (8 * r + 1) * r ∧
      (∀ l ∈ L, l ∈ S ∧ g l • x = x) ∧ ∀ y ∈ ys, Solved E (F y) b L := by
  let D := 40 * j * m / h + 1
  obtain ⟨hD, hD'⟩ := reciprocal_bound h m j hh hm hj
  have hk := band_log_bound ys F h m B r hh hcutoff hw hsum hblocks hr
  obtain ⟨L, hL, hl, hall⟩ := sampled_merging E ys F b S g x u m j h D (8 * r + 1) r
    hu hh (Nat.succ_pos _) hD hk (hblocks.trans hr) hs hw hf hedge hcut
  refine ⟨L, ?_, hl, hall⟩
  calc
    2 * h * L.length ≤ 2 * h * (D * (8 * r + 1) * r) := Nat.mul_le_mul_left _ hL
    _ = 2 * (D * h) * (8 * r + 1) * r := by ac_rfl
    _ ≤ 2 * (41 * j * m) * (8 * r + 1) * r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD'))
    _ = 82 * j * m * (8 * r + 1) * r := by
      rw [show (82 : ℕ) = 2 * 41 by decide]
      ac_rfl

end Samples

end Ramsey.Merging
