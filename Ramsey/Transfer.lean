module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Std

@[expose] public section

/-! # From local enumeration and linear containers to Ramsey colourings

This file proves the finite probability estimate and its asymptotic consequence
assuming two deterministic counting bounds, `ProperCFPY` and `LinearContainers`.
The small-doubling witnesses are padded to exactly L = floor(log₂(n!)).
Every probability is expressed by cardinalities of finite sets of coin assignments.
-/

/-! ## Sparse witnesses in arbitrary groups -/
namespace Ramsey.Transfer

open Finset
set_option autoImplicit false

/-- The left difference set, including the identity for nonempty input. -/
def diff {G : Type} [Group G] [DecidableEq G] (W : Finset G) : Finset G :=
  (W ×ˢ W).image (fun p => p.1⁻¹ * p.2)

variable {G : Type} [Group G] [DecidableEq G]

theorem mem_diff_of_mem {a b : G} {W : Finset G} (ha : a ∈ W) (hb : b ∈ W) :
    a⁻¹ * b ∈ diff W :=
  mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩

theorem diff_mono {W V : Finset G} (h : W ⊆ V) : diff W ⊆ diff V := by
  intro g hg
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := mem_image.mp hg
  exact mem_diff_of_mem (h (mem_product.mp hp).1) (h (mem_product.mp hp).2)

omit [Group G] [DecidableEq G] in
private theorem count4 (B : Finset G) (p : G → Prop) [DecidablePred p] :
    (∑ b ∈ B, if p b then (4 : ℕ) else 0) = 4 * (B.filter p).card := by
  rw [← sum_filter]
  simp [Nat.mul_comm]

/-- One row of the incidence table. Each old vertex rules out at most
    |diff W| choices for the prospective next vertex. -/
private theorem sparse_row (A W : Finset G) (hsmall : 4 * (diff W).card < 3 * A.card)
    (w : G) :
    A.card ≤ ∑ y ∈ A, if w⁻¹ * y ∉ diff W then (4 : ℕ) else 0 := by
  have hb : (A.filter (fun y => w⁻¹ * y ∈ diff W)).card ≤ (diff W).card := by
    apply card_le_card_of_injOn (fun y => w⁻¹ * y)
    · intro y hy
      exact (mem_filter.mp hy).2
    · intro y _ z _ h
      exact mul_left_cancel h
  have hsum := card_filter_add_card_filter_not (s := A) (fun y => w⁻¹ * y ∈ diff W)
  rw [count4]
  omega

/-- Double counting yields a column with at least |W|/4 new differences.
    Supports the empty starting set, for which any element of A will do. -/
theorem sparse_step (A W : Finset G) (hsmall : 4 * (diff W).card < 3 * A.card) :
    ∃ y ∈ A, y ∉ W ∧ 4 * (diff W).card + W.card ≤ 4 * (diff (insert y W)).card := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  by_cases hzero : W.card = 0
  · obtain ⟨y,hy⟩ := hA
    have hyw : y ∉ W := by simp [card_eq_zero.mp hzero]
    have hmono := card_le_card (diff_mono (subset_insert y W))
    exact ⟨y,hy,hyw,by omega⟩
  let f (w y : G) : ℕ := if w⁻¹ * y ∉ diff W then 4 else 0
  have hr : (∑ w ∈ W, A.card) ≤ ∑ w ∈ W, ∑ y ∈ A, f w y :=
    sum_le_sum (fun w _ => sparse_row A W hsmall w)
  have hc : ∃ y ∈ A, W.card ≤ ∑ w ∈ W, f w y := by
    by_contra h
    have hu : (∑ y ∈ A, ∑ w ∈ W, f w y) < ∑ _y ∈ A, W.card := by
      apply sum_lt_sum_of_nonempty hA
      intro y hy
      exact Nat.lt_of_not_ge (fun hge => h ⟨y,hy,hge⟩)
    rw [sum_comm] at hr
    have impossible := lt_of_le_of_lt hr hu
    simp [Nat.mul_comm] at impossible
  obtain ⟨y,hy,hgood⟩ := hc
  let F := W.filter (fun w => w⁻¹ * y ∉ diff W)
  have hgain : W.card ≤ 4 * F.card :=
    hgood.trans_eq (count4 W (fun w => w⁻¹ * y ∉ diff W))
  have hyw : y ∉ W := by
    intro hyw
    have hF : F.Nonempty := card_pos.mp (by omega)
    obtain ⟨w,hw⟩ := hF
    exact (mem_filter.mp hw).2 (mem_diff_of_mem (mem_filter.mp hw).1 hyw)
  have hnew : F.card ≤ (diff (insert y W) \ diff W).card := by
    apply card_le_card_of_injOn (fun w => w⁻¹ * y)
    · intro w hw
      obtain ⟨hwW,hn⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨mem_diff_of_mem (mem_insert_of_mem hwW) (mem_insert_self _ _),hn⟩
    · intro a _ b _ h
      exact inv_injective (mul_right_cancel h)
  have heq := card_sdiff_add_card_eq_card (diff_mono (subset_insert y W))
  exact ⟨y,hy,hyw,by omega⟩

/-- After r insertions, either we are done, or a quadratic lower
    bound on the number of differences is available for the next step. -/
private theorem sparse_run (A : Finset G) (r : ℕ) :
    ∃ W ⊆ A, W.card ≤ r ∧
      (3 * A.card ≤ 4 * (diff W).card ∨
        (W.card = r ∧ r * r ≤ 8 * (diff W).card + r)) := by
  induction r with
  | zero =>
    exact ⟨∅, empty_subset _, by simp, Or.inr ⟨by simp,by simp⟩⟩
  | succ i ih =>
    obtain ⟨W,hWA,hle,hstate⟩ := ih
    by_cases hd : 3 * A.card ≤ 4 * (diff W).card
    · exact ⟨W,hWA,by omega,Or.inl hd⟩
    obtain ⟨hw,hbound⟩ := hstate.resolve_left hd
    obtain ⟨y,hy,hn,hgain⟩ := sparse_step A W (by omega)
    have hcard : (insert y W).card = i+1 := by rw [card_insert_of_notMem hn, hw]
    refine ⟨insert y W, insert_subset hy hWA, hcard.le, Or.inr ⟨hcard, ?_⟩⟩
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Any m-element subset of a group has
    a witness of at most r points yielding at least 3m/4 differences
    whenever r(r − 1) ≥ 6m. -/
theorem sparse (A : Finset G) (r : ℕ) (h : r * r ≥ r + 6 * A.card) :
    ∃ W ⊆ A, W.card ≤ r ∧ 3 * A.card ≤ 4 * (diff W).card := by
  obtain ⟨W,hWA,hle,hstate⟩ := sparse_run A r
  refine ⟨W,hWA,hle,?_⟩
  omega

end Ramsey.Transfer

/-! ## Counting monochromatic windows -/
namespace Ramsey.Transfer

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Binary colourings of a finite index set correspond to subsets. -/
theorem card_bool_colorings (α : Type) [Fintype α] [DecidableEq α] :
    Fintype.card (α → Bool) = 2 ^ Fintype.card α := by
  let e : (α → Bool) ≃ Finset α :=
    { toFun := fun c => Finset.univ.filter (fun i => c i = true)
      invFun := fun U i => decide (i ∈ U)
      left_inv := by
        intro c
        funext i
        cases h : c i <;> simp [h]
      right_inv := by
        intro U
        ext i
        simp }
  exact (Fintype.card_congr e).trans Fintype.card_finset

def monoSet (S : Finset ι) : Finset (ι → Bool) :=
  Finset.univ.filter (fun c => ∀ i ∈ S, ∀ j ∈ S, c i = c j)

/-- Record one common bit and the restriction to the complement.
If the window is empty its common bit is set to false. -/
theorem mono_count (S : Finset ι) :
    (monoSet S).card * 2 ^ S.card ≤ 2 * 2 ^ Fintype.card ι := by
  let bit : (ι → Bool) → Bool := fun c =>
    if hs : S.Nonempty then c hs.choose else false
  let code : ↥(monoSet S) → Bool × (↥(Sᶜ) → Bool) :=
    fun c => (bit c.val, fun i => c.val i.val)
  have onS (c : ↥(monoSet S)) (i : ι) (hi : i ∈ S) : c.val i = bit c.val := by
    have hs : S.Nonempty := ⟨i, hi⟩
    simp only [bit, dite_eq_left hs]
    exact (Finset.mem_filter.mp c.property).2 i hi hs.choose hs.choose_spec
  have inj : Function.Injective code := by
    intro c d he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · rw [onS c i hi, onS d i hi]
      exact congrArg Prod.fst he
    · exact congrFun (congrArg Prod.snd he) ⟨i, Finset.mem_compl.mpr hi⟩
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool,
    card_bool_colorings, Fintype.card_coe] at h
  calc
    _ ≤ (2 * 2 ^ (Sᶜ).card) * 2 ^ S.card := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add, Finset.card_compl_add_card]

end Ramsey.Transfer

/-! ## The finite union bound, for the actual inverse-orbit experiment -/
namespace Ramsey.Transfer
open Finset
set_option autoImplicit false

section Inversion
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- One unused independent coin for the identity. Each actual colouring
has exactly two extensions, so this does not change probabilities. -/
def labels (G : Type) [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  (univ : Finset G).image fun g => {g, g⁻¹}

abbrev Coin (G : Type) [Group G] [Fintype G] [DecidableEq G] := ↥(labels G)

def tag (g : G) : Coin G :=
  ⟨{g, g⁻¹}, mem_image.mpr ⟨g, mem_univ _, rfl⟩⟩

theorem tag_inv (g : G) : tag g⁻¹ = tag g := by
  apply Subtype.ext
  change ({g⁻¹, (g⁻¹)⁻¹} : Finset G) = {g, g⁻¹}
  rw [inv_inv, pair_comm]

theorem tag_eq_iff (a b : G) : tag a = tag b ↔ a = b ∨ a = b⁻¹ := by
  constructor
  · intro h
    have ha : a ∈ (tag b).val := h ▸ (show a ∈ (tag a).val from mem_insert_self ..)
    simpa [tag] using ha
  · rintro (rfl|rfl)
    · rfl
    · exact tag_inv _

def palette (A : Finset G) : Finset (Coin G) := ((diff A).erase 1).image tag

theorem palette_lower (A : Finset G) :
    (diff A).card ≤ 2 * (palette A).card + 1 := by
  have hs : diff A ⊆ insert 1 ((palette A).biUnion fun s => s.val) := by
    intro g hg
    by_cases h : g = 1
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr
        ⟨tag g, mem_image.mpr ⟨g, mem_erase.mpr ⟨h,hg⟩, rfl⟩, mem_insert_self ..⟩))
  have hc : ∀ s ∈ palette A, s.val.card ≤ 2 := by
    intro s _
    have h := s.property
    obtain ⟨g, _, he⟩ := mem_image.mp h
    rw [← he]
    exact card_le_two
  have hsum := sum_le_card_nsmul (palette A) (fun s => s.val.card) 2 hc
  rw [nsmul_eq_mul, Nat.mul_comm] at hsum
  exact (card_le_card hs).trans ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_biUnion_le.trans hsum) _))

def windows (A : Finset G) : Finset (Coin G → Bool) := monoSet (palette A)

/-- A monochromatic window is exactly the graph condition, even for
empty and singleton sets. -/
theorem mem_windows {c : Coin G → Bool} {A : Finset G} :
    c ∈ windows A ↔ ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c (tag (x⁻¹ * y)) = b := by
  have aux : ∀ i ∈ palette A, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ tag (x⁻¹ * y) = i := by
    intro i hi
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hi
    obtain ⟨hne,hd⟩ := mem_erase.mp hg
    obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact ⟨x,hx,y,hy,by intro he; subst y; exact hne (inv_mul_cancel _),rfl⟩
  have inc : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → tag (x⁻¹ * y) ∈ palette A := by
    intro x hx y hy hxy
    exact mem_image.mpr ⟨_, mem_erase.mpr
      ⟨fun h => hxy (inv_mul_eq_one.mp h), mem_diff_of_mem hx hy⟩, rfl⟩
  simp only [windows, monoSet, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_cases hne : (palette A).Nonempty
    · obtain ⟨i,hi⟩ := hne
      exact ⟨c i, fun x hx y hy hxy => h _ (inc x hx y hy hxy) _ hi⟩
    · exact ⟨false, fun x hx y hy hxy => False.elim (hne ⟨_,inc x hx y hy hxy⟩)⟩
  · rintro ⟨b,h⟩ i hi j hj
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := aux _ hi
    obtain ⟨v,hv,w,hw,hvw,rfl⟩ := aux _ hj
    exact (h x hx y hy hxy).trans (h v hv w hw hvw).symm

theorem windows_anti {A B : Finset G} (h : A ⊆ B) : windows B ⊆ windows A := by
  intro c hc
  obtain ⟨b,hb⟩ := mem_windows.mp hc
  exact mem_windows.mpr ⟨b, fun x hx y hy => hb x (h hx) y (h hy)⟩

def total (G : Type) [Group G] [Fintype G] [DecidableEq G] : ℕ :=
  2 ^ Fintype.card (Coin G)

theorem total_eq : total G = Fintype.card (Coin G → Bool) :=
  (card_bool_colorings _).symm

def bad (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    Finset (Coin G → Bool) :=
  ((univ : Finset (Finset G)).filter (fun A => A.card = m)).biUnion windows

theorem bad_iff (m : ℕ) (c : Coin G → Bool) :
    c ∈ bad G m ↔ ∃ A : Finset G, m ≤ A.card ∧
      ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c (tag (x⁻¹ * y)) = b := by
  constructor
  · intro hc
    obtain ⟨A,hA,h⟩ := mem_biUnion.mp hc
    exact ⟨A, (mem_filter.mp hA).2.ge, mem_windows.mp h⟩
  · rintro ⟨A,hm,h⟩
    obtain ⟨W,hw,he⟩ := exists_subset_card_eq hm
    exact mem_biUnion.mpr ⟨W, mem_filter.mpr ⟨mem_univ _, he⟩,
      windows_anti hw (mem_windows.mpr h)⟩

/-- Uniform inequality for a whole family, retaining one bit of slack
for the erased identity. -/
theorem family_bound (F : Finset (Finset G)) (b k : ℕ)
    (size : F.card ≤ 2 ^ b) (cost : ∀ W ∈ F, k + b ≤ (palette W).card + 1) :
    (F.biUnion windows).card * 2 ^ k ≤ 4 * total G := by
  have point : ∀ W ∈ F, (windows W).card * 2 ^ (k+b) ≤ 4 * total G := by
    intro W hW
    calc
      _ ≤ (windows W).card * 2 ^ ((palette W).card + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (cost W hW))
      _ = (monoSet (palette W)).card * 2 ^ (palette W).card * 2 := by
        rw [pow_succ, ← Nat.mul_assoc]; rfl
      _ ≤ 2 * 2 ^ Fintype.card (Coin G) * 2 := Nat.mul_le_mul_right 2 (mono_count _)
      _ = _ := by unfold total; ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b)
  rw [Nat.mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  have h := sum_le_card_nsmul F (fun W => (windows W).card * 2 ^ (k+b)) _ point
  rw [nsmul_eq_mul] at h
  exact h.trans ((Nat.mul_le_mul_right _ size).trans_eq (Nat.mul_comm _ _))

end Inversion
end Ramsey.Transfer

/-! ## Two ranges in the union bound -/
namespace Ramsey.Transfer
open Finset
set_option autoImplicit false
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem diff_upper (A : Finset G) : (diff A).card ≤ A.card * A.card :=
  card_image_le.trans_eq (card_product _ _)
/-- Local set count. The ambient set need not be a subgroup. -/
def batch (Y : Finset G) (b k : ℕ) : Finset (Finset G) :=
  Y.powerset.filter fun W => W.card = b ∧ (diff W).card ≤ k*b

omit [Fintype G] in
theorem mem_batch {W Y : Finset G} {b k : ℕ} :
    W ∈ batch Y b k ↔ W ⊆ Y ∧ W.card = b ∧ (diff W).card ≤ k*b := by
  simp only [batch, mem_filter, mem_powerset]

/-- Only the small-doubling range uses this pool. -/
def smallPool (G : Type) [Group G] [Fintype G] [DecidableEq G] (m b u : ℕ) :
    Finset (Finset G) :=
  (batch (univ : Finset G) m u).biUnion fun A => A.powerset.filter fun W => W.card = b

/-- The factor 4 keeps one bit of slack for the erased identity.
We allow overlapping large layers to avoid ceiling arithmetic. -/
theorem finite_reduction (m b u : ℕ) (hm : 2 ≤ m) (hu : 1 ≤ u)
    (hb : b ≤ m) (hr : b + 6*m ≤ b*b)
    (hs : (smallPool G m b u).card ≤ 2^(m/8))
    (hl : ∀ j ≥ u, (batch (univ : Finset G) m j).card ≤ 2^(j*m/8)) :
    (bad G m).card * 2^(m/8) ≤ 4 * (m+3) * total G := by
  let F := (smallPool G m b u).filter fun W => 3*m ≤ 4*(diff W).card
  have small : (F.biUnion windows).card * 2^(m/8) ≤ 4 * total G := by
    apply family_bound F (m/8) _ ((card_filter_le _ _).trans hs)
    intro W hW
    have h₁ : 3*m ≤ 4*(diff W).card := (mem_filter.mp hW).2
    have h₂ := palette_lower W
    omega
  let B := fun j => ((batch (univ : Finset G) m j).filter
    fun A => j*m ≤ 2*(diff A).card).biUnion windows
  let D := (range (m+2)).filter fun j => u ≤ j
  have layer : ∀ j ∈ D, (B j).card * 2^(m/8) ≤ 4 * total G := by
    intro j hj
    have hju : u ≤ j := (mem_filter.mp hj).2
    apply family_bound _ (j*m/8) _ ((card_filter_le _ _).trans (hl j hju))
    intro W hW
    have hd : j*m ≤ 2*(diff W).card := (mem_filter.mp hW).2
    have hjm := Nat.le_mul_of_pos_left m (hu.trans hju)
    have hq := palette_lower W
    omega
  have large : (D.biUnion B).card * 2^(m/8) ≤ (m+2) * (4*total G) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    have h := sum_le_card_nsmul D (fun j => (B j).card * 2^(m/8)) _ layer
    rw [nsmul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_range _)))
  have contain : bad G m ⊆ F.biUnion windows ∪ D.biUnion B := by
    intro c hc
    obtain ⟨A,hA,hw⟩ := mem_biUnion.mp hc
    have he : A.card = m := (mem_filter.mp hA).2
    by_cases h : (diff A).card ≤ u*m
    · obtain ⟨W,hwA,hsz,hd⟩ := sparse A b (by rw [he]; exact hr)
      obtain ⟨U,hwU,hUA,hU⟩ := exists_subsuperset_card_eq hwA hsz (he ▸ hb : b ≤ A.card)
      have hU' := card_le_card (diff_mono hwU)
      have hp : U ∈ smallPool G m b u := mem_biUnion.mpr
        ⟨A, mem_batch.mpr ⟨subset_univ _, he, h⟩, mem_filter.mpr ⟨mem_powerset.mpr hUA, hU⟩⟩
      exact mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨U,mem_filter.mpr ⟨hp,by omega⟩,windows_anti hUA hw⟩))
    · let d := (diff A).card
      let j := d / m + 1
      have hm' : 0 < m := by omega
      have hdm : d ≤ m*m := by rw [← he]; exact diff_upper A
      have hd : d < j*m := by
        rw [show j*m = m*(d/m+1) from Nat.mul_comm _ _]
        exact Nat.lt_mul_div_succ _ hm'
      have hj : j ∈ D := by
        have hy : d/m ≤ m*m/m := Nat.div_le_div_right hdm
        rw [Nat.mul_div_cancel _ hm'] at hy
        have hx : u ≤ d/m := (Nat.le_div_iff_mul_le hm').mpr (Nat.le_of_not_ge h)
        exact mem_filter.mpr ⟨mem_range.mpr (by unfold j; omega), by unfold j; omega⟩
      have hjd : j*m ≤ 2*(diff A).card := by
        have hu' := Nat.le_mul_of_pos_left m hu
        have hdiv := Nat.div_mul_le_self d m
        rw [show j*m = d/m*m+m from Nat.succ_mul _ _]
        unfold d at *
        omega
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨j,hj,mem_biUnion.mpr ⟨A,mem_filter.mpr
          ⟨mem_batch.mpr ⟨subset_univ _,he,hd.le⟩,hjd⟩,hw⟩⟩))
  refine (Nat.mul_le_mul_right _ ((card_le_card contain).trans (card_union_le _ _))).trans ?_
  rw [Nat.add_mul]
  exact (Nat.add_le_add small large).trans_eq (by ring)

end Ramsey.Transfer

/-! ## Deterministic inputs and local enumeration -/

namespace Ramsey.Transfer
open Finset
set_option autoImplicit false

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

/-- Both logarithms here are rounded down. -/
def ell (n : ℕ) : ℕ := Nat.log 2 n.factorial
def tee (n : ℕ) : ℕ := Nat.log 2 (ell n)

/-- A local version of the CFPY counting estimate specialized to left differences.
The integer c absorbs the cost of the proper-colouring refinement. -/
def LocalCFPY (c : ℕ) : Prop :=
  ∀ (n : ℕ) (Y : Finset (Sym n)) (b k : ℕ), 2 ≤ b → 1 ≤ k →
    (batch Y b k).card ≤ Y.card ^ (c * (k + (Nat.log 2 b + 1))) * (c*k)^b

/-- Deterministic containment of all m-sets with at most jm differences. -/
def Covers (n a m j : ℕ) : Prop :=
  ∃ Q : Finset (Finset (Sym n)), Q.card ≤ 2^(a*j*ell n) ∧
    (∀ Y ∈ Q, Y.card ≤ n^5) ∧
    ∀ A ∈ batch (univ : Finset (Sym n)) m j, ∃ Y ∈ Q, A ⊆ Y

/-- The constant in the exponent precedes the choice of C. The degree
threshold may depend on C, but must be uniform over j in the given range. -/
def LinearContainers (a : ℕ) : Prop :=
  ∃ C₀ : ℕ, ∀ C ≥ C₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j : ℕ, 1 ≤ j → j ≤ tee n →
    Covers n a (C * ell n) j

theorem local_count {n a m j b k c : ℕ} (hc : LocalCFPY c)
    (hQ : Covers n a m j) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hsize : n^5 ≤ 2^(15*tee n))
    (hcost : 15*tee n * (c * (k + (Nat.log 2 b + 1))) ≤ ell n)
    (F : Finset (Finset (Sym n)))
    (hF : ∀ W ∈ F, W.card = b ∧ (diff W).card ≤ k*b ∧
      ∃ A ∈ batch (univ : Finset (Sym n)) m j, W ⊆ A) :
    F.card ≤ 2^(a*j*ell n + ell n) * (c*k)^b := by
  obtain ⟨Q,qn,qsize,qcover⟩ := hQ
  have hsub : F ⊆ Q.biUnion (fun Y => batch Y b k) := by
    intro W hW
    obtain ⟨hw, hdiff, A,ha,hWA⟩ := hF W hW
    obtain ⟨Y,hY,hAY⟩ := qcover A ha
    exact mem_biUnion.mpr ⟨Y,hY,mem_batch.mpr ⟨hWA.trans hAY, hw,hdiff⟩⟩
  have hlocal : ∀ Y ∈ Q, (batch Y b k).card ≤ 2^(ell n) * (c*k)^b := by
    intro Y hY
    refine (hc n Y b k hb hk).trans (Nat.mul_le_mul_right _ ?_)
    exact (Nat.pow_le_pow_left ((qsize Y hY).trans hsize) _).trans
      ((Nat.pow_mul _ _ _).symm.le.trans (Nat.pow_le_pow_right (by decide) hcost))
  have hu := sum_le_card_nsmul Q (fun Y => (batch Y b k).card) _ hlocal
  rw [nsmul_eq_mul] at hu
  rw [pow_add, Nat.mul_assoc]
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (hu.trans (Nat.mul_le_mul_right _ qn)))

end Ramsey.Transfer
/-! ## Uniform integer estimates -/
namespace Ramsey.Transfer
open Finset
set_option autoImplicit false

private theorem big_square_step (x y v : ℕ) (step : 3*y ≤ 4*x)
    (bound : x*x ≤ v) : y*y ≤ v*2 := by
  have sq := Nat.mul_le_mul step step
  rw [Nat.mul_mul_mul_comm 3 _ 3, Nat.mul_mul_mul_comm 4 _ 4] at sq
  change 9*(y*y) ≤ 16*(x*x) at sq
  omega

private theorem big_square_block (j : ℕ) (hj : 64 ≤ j) :
    (16*(j+1)) * (16*(j+1)) ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 64 ≤ j
    · rw [Nat.pow_succ 2 j]
      exact big_square_step _ _ _ (by omega) (ih h)
    · have jval : j = 63 := by omega
      subst j
      decide

private theorem big_base (a K : ℕ) (h : 1024 * (a+1) ≤ K) :
    a*K ≤ 2^(K/16) := by
  have h₁ : a ≤ 16*(K/16+1) := by omega
  have h₂ : K ≤ 16*(K/16+1) := by omega
  exact Nat.le_trans (Nat.mul_le_mul h₁ h₂) (big_square_block (K/16) (by omega))


/-- A coarse lower bound on factorial growth suffices for all local costs. -/
theorem n_le_ell_succ (n : ℕ) : n ≤ ell n + 1 := by
  have h : 2^(n-1) ≤ n.factorial := by
    induction n with
    | zero => decide
    | succ n ih =>
      cases n with
      | zero => decide
      | succ n =>
        simp only [Nat.succ_sub_one] at ih ⊢
        rw [Nat.pow_succ, Nat.factorial_succ, Nat.mul_comm]
        exact Nat.mul_le_mul (by omega) ih
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  unfold ell
  omega

private theorem size_cost {n : ℕ} (ht : 1 ≤ tee n) : n^5 ≤ 2^(15*tee n) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (ell n)
  have h1 : n ≤ 2^(tee n + 1) := (n_le_ell_succ n).trans h
  have h2 := Nat.pow_le_pow_left h1 5
  rw [← Nat.pow_mul] at h2
  exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem local_cost {n c k b : ℕ} (ht : 1024*(75*c+1) ≤ tee n)
    (hL : 2 ≤ ell n) (hk : k ≤ tee n) (hb : Nat.log 2 b + 1 ≤ 4*tee n) :
    15*tee n * (c * (k + (Nat.log 2 b + 1))) ≤ ell n := by
  have h₁ := big_base (75*c) (tee n) ht
  have h₂ : tee n ≤ 2^(tee n/16) := by
    have h' := big_square_block (tee n/16) (by omega)
    exact (show tee n ≤ 16*(tee n/16+1) by omega).trans
       ((Nat.le_mul_of_pos_right _ (show 0 < 16*(tee n/16+1) by omega)).trans h')
  calc
    _ ≤ 15*tee n * (c * (5*tee n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (75*c*tee n) * tee n := by ring
    _ ≤ 2^(tee n/16) * 2^(tee n/16) := Nat.mul_le_mul h₁ h₂
    _ ≤ 2^tee n := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ell n := Nat.pow_log_le_self _ (by omega)

private theorem log_cost {n C b : ℕ} (hC : C ≤ tee n) (ht : 1 ≤ tee n)
    (hb : b ≤ C*ell n) : Nat.log 2 b + 1 ≤ 4*tee n := by
  have hc : C ≤ 2^tee n := hC.trans Nat.lt_two_pow_self.le
  have hL : ell n < 2^(tee n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : b < 2^(4*tee n) := by
    refine (hb.trans (Nat.mul_le_mul_right _ hc)).trans_lt ?_
    have h := Nat.mul_lt_mul_of_pos_left hL (Nat.two_pow_pos (tee n))
    rw [← pow_add] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.log_lt_of_lt_pow' (by omega) hl

private theorem combined_count (K c b m j u v : ℕ)
    (hb : 16*u ≤ j*m) (hbase : c*K ≤ 2^v) (hv : 16*(v*b) ≤ j*m) :
    2^u * (c*K)^b ≤ 2^(j*m/8) := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase b)).trans ?_
  rw [← Nat.pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Ramsey.Transfer

namespace Ramsey.Transfer
open Finset
set_option autoImplicit false

private theorem large_count {n a c u C : ℕ} (hc : LocalCFPY c)
    (hQ : ∀ j, 1 ≤ j → j ≤ tee n → Covers n a (C * ell n) j)
    (ht : 1024*(75*c+1) ≤ tee n) (hL : 2 ≤ ell n) (hCT : C ≤ tee n)
    (hu : 1024*(c+1) ≤ u) (hC : 16*(a+1) ≤ C) (hC' : 160*c ≤ C)
    (j : ℕ) (hj : u ≤ j) :
    (batch (univ : Finset (Sym n)) (C*ell n) j).card ≤ 2^(j*(C*ell n)/8) := by
  have hp : 1 ≤ j := by omega
  have hm : 2 ≤ C*ell n := hL.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hb := log_cost hCT (by omega) (le_refl _)
  have hbase := big_base c j (hu.trans hj)
  have hv : 16 * (j/16 * (C * ell n)) ≤ j * (C * ell n) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases hx : j ≤ tee n
  · have hloc := local_count hc (hQ j hp hx) hm hp (size_cost (by omega))
      (local_cost ht hL hx hb) (batch (univ : Finset (Sym n)) (C*ell n) j)
      (fun A hA => ⟨(mem_batch.mp hA).2.1, (mem_batch.mp hA).2.2, A, hA, Subset.rfl⟩)
    refine hloc.trans (combined_count _ _ _ _ _ _ _ ?_ hbase hv)
    calc
      _ ≤ 16*(a*j*ell n + j*ell n) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hp) _)
      _ = j*(16*(a+1)*ell n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)
  · have hN : (univ : Finset (Sym n)).card ≤ 2^(2*ell n) := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]
      have hf : n.factorial < 2^(ell n + 1) := Nat.lt_pow_succ_log_self (by decide) _
      exact hf.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    refine (hc n univ _ _ hm hp).trans
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)).trans ?_)
    rw [← Nat.pow_mul]
    refine combined_count _ _ _ _ _ _ _ ?_ hbase hv
    calc
      _ ≤ 16*(2*ell n*(c*(5*j))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (by omega)))
      _ = j*(160*c*ell n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC')

private theorem small_count {n a c u C : ℕ} (hc : LocalCFPY c)
    (hQ : Covers n a (C * ell n) u)
    (ht : 1024*(75*c+1) ≤ tee n) (hL : 2 ≤ ell n) (hCT : u*C ≤ tee n)
    (hu : 1 ≤ u) (hC : 16*(a*u+1) ≤ C) (hC' : 1024*(c*u+1) ≤ C) :
    (smallPool (Sym n) (C*ell n) (ell n) u).card ≤ 2^(C*ell n/8) := by
  have hp : 1 ≤ u*C := (Nat.le_mul_of_pos_left _ hu : C ≤ u*C) |>.trans' (by omega)
  have hb := log_cost ((Nat.le_mul_of_pos_left _ hu).trans hCT)
    (by omega) (Nat.le_mul_of_pos_left (ell n) (show 0 < C by omega))
  have hloc := local_count hc hQ hL hp (size_cost (by omega)) (local_cost ht hL hCT hb)
    (smallPool (Sym n) (C*ell n) (ell n) u) (by
      intro W hW
      obtain ⟨A,hA,hW⟩ := mem_biUnion.mp hW
      obtain ⟨hsub,hsz⟩ := mem_filter.mp hW
      have hWA := mem_powerset.mp hsub
      refine ⟨hsz,?_,A,hA,hWA⟩
      rw [Nat.mul_assoc]
      exact (card_le_card (diff_mono hWA)).trans (mem_batch.mp hA).2.2)
  have hbase : c*(u*C) ≤ 2^(C/16) := by
    rw [← Nat.mul_assoc]
    exact big_base _ _ hC'
  have hv : 16*(C/16*ell n) ≤ 1*(C*ell n) := by
    rw [one_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hbudget : 16*(a*u*ell n + ell n) ≤ 1*(C*ell n) := by
    rw [one_mul, ← Nat.succ_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hC
  have h := hloc.trans (combined_count _ _ _ _ _ _ _ hbudget hbase hv)
  rwa [one_mul] at h

/-- The finite, uniform failure estimate. All counting inputs are explicit. -/
theorem transfer {n a c u C : ℕ} (hc : LocalCFPY c)
    (hQ : ∀ j, 1 ≤ j → j ≤ tee n → Covers n a (C * ell n) j)
    (ht : 1024*(75*c+1) ≤ tee n) (hL : 6*C + 1 ≤ ell n) (hCT : u*C ≤ tee n)
    (hu : 1024*(c+1) ≤ u) (hC : 16*(a*u+1) ≤ C) (hC' : 1024*(c*u+1) ≤ C) :
    (bad (Sym n) (C*ell n)).card * 2^(C*ell n/8) ≤ 4*(C*ell n+3)*total (Sym n) := by
  have hup : 1 ≤ u := by omega
  have hcp : 1 ≤ C := by omega
  have hlt : 2 ≤ ell n := by omega
  have hUT : u ≤ tee n := (Nat.le_mul_of_pos_right _ hcp).trans hCT
  have hct : C ≤ tee n := (Nat.le_mul_of_pos_left _ hup).trans hCT
  have hca : 16*(a+1) ≤ C := by have := Nat.le_mul_of_pos_right a hup; omega
  have hcc : 160*c ≤ C := by have := Nat.le_mul_of_pos_right c hup; omega
  have hb := Nat.le_mul_of_pos_left (ell n) hcp
  refine finite_reduction _ _ _ (hlt.trans hb) hup hb ?_
    (small_count hc (hQ u hup hUT) ht hlt hCT hup hC hC')
    (large_count hc hQ ht hlt hct hu hca hcc)
  calc
    _ = (6*C+1)*ell n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hL

end Ramsey.Transfer

/-! ## Eventual bounds and the symmetric-group statement -/

namespace Ramsey.Transfer
open Finset
set_option autoImplicit false

private theorem tail_bound (k m : ℕ) (hm : 9216 + 16*k ≤ m) :
    2^k * (4*(m+3)) ≤ 2^(m/8) := by
  have h : 4*(m+3) ≤ 2^(m/16) :=
    (show 4*(m+3) ≤ 8*m by omega).trans (big_base 8 _ (by omega))
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- An integer formulation of convergence of the failure probability to zero.
A target size m is bad if some m-set has all its nontrivial differences
of either one of the two colours. -/
def HighProbability : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    2^k * (bad (Sym n) (C*ell n)).card ≤ total (Sym n)

/-- First choose the counting constants, then the layer threshold u,
then the prefactor C and finally the degree threshold. -/
theorem high_probability_of_inputs (count : ∃ c, LocalCFPY c)
    (cover : ∃ a, LinearContainers a) : HighProbability := by
  obtain ⟨c,hc⟩ := count
  obtain ⟨a,C₁,hcover⟩ := cover
  let u := 1024*(c+1)
  let C₀ := C₁ + 16*(a*u+1) + 1024*(c*u+1)
  refine ⟨C₀, by unfold C₀; omega, ?_⟩
  intro C hC k
  have hC₁ : C₁ ≤ C := by unfold C₀ at hC; omega
  have hca : 16*(a*u+1) ≤ C := by unfold C₀ at hC; omega
  have hcc : 1024*(c*u+1) ≤ C := (Nat.le_add_left _ _).trans hC
  obtain ⟨n₁,hQ⟩ := hcover C hC₁
  let T := 1024*(75*c+1) + u*C + (6*C+1) + (9216 + 16*k)
  refine ⟨n₁ + 2^T + 1, ?_⟩
  intro n hn
  have hL := n_le_ell_succ n
  have ht : T ≤ tee n :=
    Nat.le_log_of_pow_le (by decide) (show 2^T ≤ ell n by omega)
  have hTL : T ≤ ell n := ht.trans (Nat.log_le_self _ _)
  have hcost : 1024*(75*c+1) ≤ tee n := (Nat.le_add_right _ _).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ht))
  have hsize : 6*C+1 ≤ ell n := by unfold T at hTL; omega
  have hCT : u*C ≤ tee n := by unfold T at ht; omega
  have hm : 9216 + 16*k ≤ C*ell n := by
    have hle := Nat.le_mul_of_pos_left (ell n) (show 0 < C by omega)
    unfold T at hTL
    omega
  have hn₁ : n₁ ≤ n := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hn)
  have hfinite := transfer hc (hQ n hn₁) hcost hsize hCT (le_refl _) hca hcc
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*(C*ell n+3) by omega)
  calc
    _ = (bad (Sym n) (C*ell n)).card * (2^k * (4*(C*ell n+3))) := by ring
    _ ≤ (bad (Sym n) (C*ell n)).card * 2^(C*ell n/8) :=
        Nat.mul_le_mul_left _ (tail_bound _ _ hm)
    _ ≤ 4*(C*ell n+3)*total (Sym n) := hfinite
    _ = _ := Nat.mul_comm _ _

/-- The colour at the identity is immaterial. Restricting c to nonidentity
elements gives exactly the Cayley graph formulation. -/
def GraphBound : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ c : Sym n → Bool, (∀ g, c g⁻¹ = c g) ∧
    ∀ A : Finset (Sym n),
      (∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c (x⁻¹ * y) = b) →
      A.card ≤ C * Nat.log 2 n.factorial

/-- A strict first-moment estimate yields an inverse-symmetric colouring. -/
theorem colouring_of_strict_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hbad : (bad G m).card < total G) :
    ∃ c : G → Bool, (∀ g, c g⁻¹ = c g) ∧
      ∀ A : Finset G, (∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c (x⁻¹ * y) = b) →
      A.card < m := by
  rw [total_eq] at hbad
  have he : ∃ c, c ∉ bad G m := by
    by_contra hn
    have hall : (univ : Finset (Coin G → Bool)) ⊆ bad G m := by
      intro c _
      exact Classical.byContradiction (fun hmem => hn ⟨c,hmem⟩)
    exact Nat.not_le_of_lt hbad (by simpa only [card_univ] using card_le_card hall)
  obtain ⟨c,hc⟩ := he
  refine ⟨fun g => c (tag g), fun g => congrArg c (tag_inv g), ?_⟩
  intro A hmono
  exact Nat.lt_of_not_ge (fun hle => hc ((bad_iff _ _).mpr ⟨A,hle,hmono⟩))

theorem graph_of_tail (h : HighProbability) : GraphBound := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨n₀, h₀⟩ := h C (le_refl _) 1
  let C' := max C n₀.factorial
  have hcc : C ≤ C' := le_max_left _ _
  refine ⟨C', hC.trans hcc, ?_⟩
  intro n hn
  by_cases hbig : n₀ ≤ n
  · have htotal : 0 < total (Sym n) := Nat.two_pow_pos _
    have hsmall : (bad (Sym n) (C*ell n)).card < total (Sym n) := by
      have hh := h₀ n hbig
      rw [pow_one] at hh
      omega
    obtain ⟨c,hc,hmono⟩ := colouring_of_strict_bound hsmall
    refine ⟨c,hc,?_⟩
    intro A hA
    exact (hmono A hA).le.trans (Nat.mul_le_mul_right _ hcc)
  · refine ⟨fun _ => false,fun _ => rfl,?_⟩
    intro A _
    have hA := A.card_le_univ
    rw [Fintype.card_perm,Fintype.card_fin] at hA
    have hfac : n.factorial ≤ n₀.factorial :=
      Nat.factorial_le (Nat.le_of_not_ge hbig)
    have hpos : 0 < ell n := by have := n_le_ell_succ n; omega
    exact hA.trans (hfac.trans ((show n₀.factorial ≤ C' from le_max_right _ _).trans
      (Nat.le_mul_of_pos_right _ hpos)))

/-- The main conditional theorem. The two enumerative hypotheses are
ordinary arguments, so Lean displays what remains to be supplied. -/
theorem graph_of_inputs (count : ∃ c, LocalCFPY c)
    (cover : ∃ a, LinearContainers a) : GraphBound :=
  graph_of_tail (high_probability_of_inputs count cover)

end Ramsey.Transfer

/-! ## From proper edge colouring to local difference counting

Order vertices by a fixed injection into the naturals, and orient each edge
downwards. For each directed difference g the resulting edges are a union
of paths. One parity bit suffices to split these paths into matchings.
This auxiliary colouring never affects the probability space.
-/

namespace Ramsey.Transfer
open Finset
set_option autoImplicit false

variable {G : Type} [Group G]

/-- Parity of the length of the descending g-path starting at x. -/
def phase (r : G → ℕ) (g x : G) : Bool :=
  if r (x*g) < r x then !(phase r g (x*g)) else false
termination_by r x
decreasing_by assumption

def directed (r : G → ℕ) (x y : G) : G × Bool :=
  (x⁻¹ * y, phase r (x⁻¹ * y) x)

def refined (r : G → ℕ) (x y : G) : G × Bool :=
  if r y < r x then directed r x y else directed r y x

theorem refined_symm {r : G → ℕ} (hr : Function.Injective r) (x y : G) :
    refined r x y = refined r y x := by
  by_cases h : x = y
  · subst y; rfl
  have hne : r x ≠ r y := fun he => h (hr he)
  unfold refined
  split <;> split <;> first | rfl | omega

private theorem paths {r : G → ℕ} {x y z : G} (h : r x < r z) :
    directed r x y ≠ directed r z x := by
  intro he
  have hg : x⁻¹*y = z⁻¹*x := congrArg Prod.fst he
  have hp : phase r (x⁻¹*y) x = phase r (z⁻¹*x) z := congrArg Prod.snd he
  rw [hg] at hp
  have step : phase r (z⁻¹*x) z = !(phase r (z⁻¹*x) x) := by
    rw [phase]
    simp only [mul_inv_cancel_left, ite_eq_left h]
  rw [step] at hp
  cases hv : phase r (z⁻¹*x) x <;> simp [hv] at hp

theorem refined_proper {r : G → ℕ} (hr : Function.Injective r) (x y z : G)
    (hxy : x ≠ y) (hxz : x ≠ z) (he : refined r x y = refined r x z) : y = z := by
  have hy : r x ≠ r y := fun h => hxy (hr h)
  have hz : r x ≠ r z := fun h => hxz (hr h)
  unfold refined at he
  split at he <;> split at he
  · exact mul_left_cancel (show x⁻¹ * y = x⁻¹ * z from congrArg Prod.fst he)
  · exact (paths (by omega : r x < r z) he).elim
  · exact (paths (by omega : r x < r y) he.symm).elim
  · exact inv_injective (mul_right_cancel
      (show y⁻¹ * x = z⁻¹ * x from congrArg Prod.fst he))

/-- The colours of edges in the complete graph induced on W.
No diagonal entries are included. -/
def colours {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → α → β) (W : Finset α) : Finset β :=
  ((W ×ˢ W).filter fun p => p.1 ≠ p.2).image (fun p => f p.1 p.2)

theorem refined_count [DecidableEq G] (r : G → ℕ) (W : Finset G) :
    (colours (refined r) W).card ≤ 2*(diff W).card := by
  have hsub : colours (refined r) W ⊆ diff W ×ˢ (univ : Finset Bool) := by
    intro q hq
    obtain ⟨⟨x,y⟩, hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    change (refined r x y).1 ∈ diff W
    unfold refined
    split
    · exact mem_diff_of_mem hx hy
    · exact mem_diff_of_mem hy hx
  simpa only [card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
    using card_le_card hsub

/-- The proper-edge-colouring counting input of Conlon, Fox, Pham and
Yepremyan, written with integer parameters and an enlarged integer constant.
Only restrictions of proper colourings to finite vertex sets are needed. -/
def ProperCFPY (c : ℕ) : Prop :=
  ∀ (α β : Type) [DecidableEq α] [DecidableEq β] (Y : Finset α) (f : α → α → β),
    (∀ x y, f x y = f y x) →
    (∀ x y z, x ≠ y → x ≠ z → f x y = f x z → y = z) →
    ∀ (b k : ℕ), 2 ≤ b → 1 ≤ k →
      (Y.powerset.filter fun W => W.card = b ∧ (colours f W).card ≤ k*b).card ≤
        Y.card ^ (c * (k + (Nat.log 2 b + 1))) * (c*k)^b

theorem local_of_proper {c : ℕ} (h : ProperCFPY c) : LocalCFPY (2*c) := by
  intro n Y b k hb hk
  let r : Sym n → ℕ := fun x => (Fintype.equivFin (Sym n) x).val
  have hr : Function.Injective r := fun _ _ e =>
    (Fintype.equivFin (Sym n)).injective (Fin.ext e)
  let f := refined r
  have hsub : batch Y b k ⊆ Y.powerset.filter
      (fun W => W.card = b ∧ (colours f W).card ≤ 2*k*b) := by
    intro W hW
    obtain ⟨hY,hbW,hd⟩ := mem_batch.mp hW
    refine mem_filter.mpr ⟨mem_powerset.mpr hY,hbW,?_⟩
    rw [Nat.mul_assoc]
    exact (refined_count r W).trans (Nat.mul_le_mul_left _ hd)
  refine ((card_le_card hsub).trans
    (h _ _ Y f (refined_symm hr) (refined_proper hr) b (2*k) hb (by omega))).trans ?_
  rw [show c * (2 * k) = 2*c*k by ring]
  apply Nat.mul_le_mul_right
  by_cases hy : 0 < Y.card
  · apply Nat.pow_le_pow_right hy
    rw [Nat.mul_comm 2 c, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · have hy0 := Nat.eq_zero_of_not_pos hy
    rw [hy0]
    by_cases hc : c = 0
    · simp [hc]
    · have hpos : 0 < c * (2*k + (Nat.log 2 b + 1)) := Nat.mul_pos (by omega) (by omega)
      rw [Nat.zero_pow hpos]
      exact Nat.zero_le _

/-- Final implication using the original type of CFPY hypothesis. -/
theorem graph_of_proper_count (count : ∃ c, ProperCFPY c)
    (cover : ∃ a, LinearContainers a) : GraphBound := by
  obtain ⟨c,h⟩ := count
  exact graph_of_inputs ⟨2*c,local_of_proper h⟩ cover

end Ramsey.Transfer

namespace Ramsey.Transfer
open Finset
set_option autoImplicit false

theorem high_probability_of_proper_count (count : ∃ c, ProperCFPY c)
    (cover : ∃ a, LinearContainers a) : HighProbability := by
  obtain ⟨c,h⟩ := count
  exact high_probability_of_inputs ⟨2*c,local_of_proper h⟩ cover

/-! ## Weighted witness families

Here the family can mix arbitrary palette sizes. Multiplication by the number
of all coin assignments removes every denominator from the probability sum.
-/

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- Integer numerator for the weight 2^(1-q), with denominator total G. -/
def weight (W : Finset G) : ℕ := 2^(Fintype.card (Coin G) + 1 - (palette W).card)

/-- Empty windows and singletons also satisfy this upper bound, with slack. -/
theorem windows_le_weight (W : Finset G) : (windows W).card ≤ weight W := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (palette W).card)
  unfold weight
  have hq := (palette W).card_le_univ
  rw [← Nat.pow_add, Nat.sub_add_cancel (by omega), Nat.pow_succ, Nat.mul_comm _ 2]
  exact mono_count (palette W)

/-- Every m-set must contain at least one member of the family. Witness
selection may depend on the target set. Events may overlap arbitrarily. -/
theorem weighted_bound (F : Finset (Finset G)) (m : ℕ)
    (hit : ∀ A : Finset G, A.card = m → ∃ W ∈ F, W ⊆ A) :
    (bad G m).card ≤ ∑ W ∈ F, weight W := by
  have hsub : bad G m ⊆ F.biUnion windows := by
    intro c hc
    obtain ⟨A,hA,hw⟩ := mem_biUnion.mp hc
    obtain ⟨W,hW,hWA⟩ := hit A (mem_filter.mp hA).2
    exact mem_biUnion.mpr ⟨W,hW,windows_anti hWA hw⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun W _ => windows_le_weight W))

/-- A finite certificate criterion for an arbitrary group. -/
theorem colouring_of_weighted_family (F : Finset (Finset G)) (m : ℕ)
    (hit : ∀ A : Finset G, A.card = m → ∃ W ∈ F, W ⊆ A)
    (cost : ∑ W ∈ F, weight W < total G) :
    ∃ c : G → Bool, (∀ g, c g⁻¹ = c g) ∧
      ∀ A : Finset G, (∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c (x⁻¹ * y) = b) →
      A.card < m :=
  colouring_of_strict_bound ((weighted_bound F m hit).trans_lt cost)

end Ramsey.Transfer
