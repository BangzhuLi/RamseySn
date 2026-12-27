module

public import Ramsey.TreeBase
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Encoding via ternary generation

A connected quarter of a set A using u labels can be grown from a root
and two representatives of each label by applying x y⁻¹ z inside A.
When |A⁻¹A| ≤ k |A|, at most 4k additional seeds suffice to generate
all of A by the same rule. Counting all choices of triples gives an
elementary, deliberately coarse bound with no spanning-tree coding.
-/

namespace Ramsey.Tree
open Finset Ramsey.Transfer
open scoped Classical
set_option autoImplicit false

variable {G : Type} [Group G] [DecidableEq G]
variable {A B S C U : Finset G} {m k u : ℕ}

/-- The partial closure property is required only for products lying in A. -/
def ClosedIn (A U : Finset G) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x * (y⁻¹ * z) ∈ A → x * (y⁻¹ * z) ∈ U

private theorem step {x y : G} (h : ClosedIn A U) (hy : y ∈ A)
    (hd : x⁻¹ * y ∈ diff U) (hx : x ∈ U) : y ∈ U := by
  obtain ⟨⟨a,b⟩,hh,eq⟩ := mem_image.mp hd
  change a⁻¹ * b = x⁻¹ * y at eq
  obtain ⟨ha,hb⟩ := mem_product.mp hh
  have he : x * (a⁻¹ * b) = y := by rw [eq, mul_inv_cancel_left]
  have key := h x hx a ha b hb
  rw [he] at key
  exact key hy

private theorem across {x y : G} (h : ClosedIn A U) (hs : S ⊆ diff U)
    (e : Relation.EqvGen (fun a b => a ∈ A ∧ b ∈ A ∧ a⁻¹ * b ∈ S) x y) :
    x ∈ U ↔ y ∈ U := by
  induction e with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  | rel a b he =>
    obtain ⟨ha,hb,hg⟩ := he
    have h' := hs hg
    refine ⟨step h hb h', step h ha ?_⟩
    obtain ⟨⟨c,d⟩,hm,eq⟩ := mem_image.mp h'
    change c⁻¹ * d = a⁻¹ * b at eq
    obtain ⟨hc,hd⟩ := mem_product.mp hm
    have hi : d⁻¹ * c = b⁻¹ * a := by simpa using congrArg Inv.inv eq
    rw [← hi]
    exact mem_diff_of_mem hd hc

private theorem representatives (hs : S ⊆ diff A) :
    ∃ R ⊆ A, R.card ≤ 2*S.card ∧ S ⊆ diff R := by
  have pick (z : ↥S) : ∃ p : G × G, p ∈ A ×ˢ A ∧ p.1⁻¹ * p.2 = z.val :=
    mem_image.mp (hs z.property)
  choose p hp eq using pick
  let L := univ.image fun z : ↥S => (p z).1
  let R := univ.image fun z : ↥S => (p z).2
  have hL : L ⊆ A := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hp z)).1
  have hR : R ⊆ A := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (hp z)).2
  refine ⟨L ∪ R, union_subset hL hR, ?_, ?_⟩
  · have h₁ : L.card ≤ S.card := card_image_le.trans (by simp)
    have h₂ : R.card ≤ S.card := card_image_le.trans (by simp)
    exact (card_union_le _ _).trans (by omega)
  · intro g hg
    let z : ↥S := ⟨g, hg⟩
    have hl : (p z).1 ∈ L := mem_image_of_mem _ (mem_univ z)
    have hr : (p z).2 ∈ R := mem_image_of_mem _ (mem_univ z)
    have he : (p z).1⁻¹ * (p z).2 = g := eq z
    rw [← he]
    exact mem_diff_of_mem (mem_union_left _ hl) (mem_union_right _ hr)

/-- Adding one free vertex with no ternary representation creates at
least |B| new directed differences. -/
private theorem increment {a : G} (hB : B ⊆ C)
    (fresh : ∀ b ∈ B, b⁻¹ * a ∉ diff C) :
    (diff C).card + B.card ≤ (diff (insert a C)).card := by
  let f (b : G) := b⁻¹ * a
  have hi : Function.Injective f := by
    intro x y e
    exact inv_injective (mul_right_cancel e)
  have hd : Disjoint (diff C) (B.image f) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact fresh b hb hx
  have hs : diff C ∪ B.image f ⊆ diff (insert a C) := by
    apply union_subset (diff_mono (subset_insert _ _))
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact mem_diff_of_mem (mem_insert_of_mem (hB hb)) (mem_insert_self _ _)
  have h := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injective _ hi] at h
  exact h

/-- At most 4k additional vertices suffice once a quarter of A is known. -/
theorem extend_quarter (hB : B ⊆ A) (ht : A.card ≤ 4 * B.card)
    (hm : 0 < A.card) (hk : (diff A).card ≤ k*A.card) :
    ∃ D ⊆ A, D.card ≤ 4*k ∧
      ∀ U, B ∪ D ⊆ U → ClosedIn A U → A ⊆ U := by
  let pool := A.powerset.filter fun D => D.card * B.card ≤ (diff (B ∪ D)).card
  have empty : (∅ : Finset G) ∈ pool := by simp [pool]
  obtain ⟨D,hd,hmax⟩ := exists_max_image pool Finset.card ⟨_,empty⟩
  obtain ⟨hs,hdiff⟩ := mem_filter.mp hd
  have hD := mem_powerset.mp hs
  have hC : B ∪ D ⊆ A := union_subset hB hD
  have hbd : D.card ≤ 4*k := by
    have hpos : 0 < B.card := by omega
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ (diff (B ∪ D)).card := hdiff
      _ ≤ (diff A).card := card_le_card (diff_mono hC)
      _ ≤ k*A.card := hk
      _ ≤ k * (4*B.card) := Nat.mul_le_mul_left _ ht
      _ = (4*k)*B.card := by rw [← mul_assoc, mul_comm k]
  refine ⟨D,hD,hbd,?_⟩
  intro U hU h a ha
  by_contra hna
  have had : a ∉ D := fun hmem => hna (hU (mem_union_right _ hmem))
  have fresh : ∀ b ∈ B, b⁻¹ * a ∉ diff (B ∪ D) := by
    intro b hb hg
    exact hna (step h ha (diff_mono hU hg) (hU (mem_union_left _ hb)))
  have hinc := increment subset_union_left fresh
  have hval : insert a D ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hD), ?_⟩
    rw [card_insert_of_notMem had, Nat.add_mul, one_mul, Finset.union_insert]
    exact (Nat.add_le_add_right hdiff _).trans hinc
  have he := hmax _ hval
  rw [card_insert_of_notMem had] at he
  omega

/-- Seed set with the property that no proper relative closure can contain it. -/
theorem seeds_of_large (hm : 0 < A.card) (hk : (diff A).card ≤ k*A.card)
    (h : Large A u) :
    ∃ R : Finset G, R.Nonempty ∧ R ⊆ A ∧ R.card ≤ 2*u+4*k+1 ∧
      ∀ U, R ⊆ U → ClosedIn A U → A ⊆ U := by
  obtain ⟨B,S,hB,ht,hs,hu,hconn⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨L,hl,hc,he⟩ := representatives hs
  obtain ⟨D,hd,hbd,hforce⟩ := extend_quarter hB ht hm hk
  refine ⟨insert x (L ∪ D), ⟨x,mem_insert_self _ _⟩,
    insert_subset (hB hx) (union_subset hl hd), ?_, ?_⟩
  · have := card_union_le L D
    exact (card_insert_le _ _).trans (by omega)
  · intro U hU hclosed
    have hxU := hU (mem_insert_self _ _)
    have hLU : L ⊆ U := fun _ hz => hU (mem_insert_of_mem (mem_union_left _ hz))
    have hDU : D ⊆ U := fun _ hz => hU (mem_insert_of_mem (mem_union_right _ hz))
    refine hforce U (union_subset ?_ hDU) hclosed
    intro y hy
    exact (across hclosed (he.trans (diff_mono hLU)) (hconn x hx y hy)).mp hxU

def seedPool (Y : Finset G) (d : ℕ) : Finset (Finset G) :=
  univ.image fun f : Fin d → ↥Y => univ.image fun i => (f i).val

omit [Group G] in
private theorem seedPool_card (Y : Finset G) (d : ℕ) :
    (seedPool Y d).card ≤ Y.card^d := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

omit [Group G] in
private theorem seedPool_mem {Y R : Finset G} {d : ℕ} (hn : R.Nonempty)
    (hs : R ⊆ Y) (hc : R.card ≤ d) : R ∈ seedPool Y d := by
  classical
  let : Nonempty ↥R := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥R ≤ Fintype.card (Fin d) by simpa)
  obtain ⟨f,hf⟩ := e.injective.hasLeftInverse
  let g (i : Fin d) : ↥Y := ⟨(f i).val, hs (f i).property⟩
  refine mem_image.mpr ⟨g,mem_univ _,?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (f i).property
  · intro ha
    refine mem_image.mpr ⟨e ⟨a,ha⟩,mem_univ _,?_⟩
    exact congrArg Subtype.val (hf ⟨a,ha⟩)

def nextSets (m : ℕ) (R : Finset G) : Finset (Finset G) :=
  if R.card ≤ m then
    (R ×ˢ (R ×ˢ R)).image fun p => insert (p.1 * (p.2.1⁻¹ * p.2.2)) R
  else ∅

private theorem nextSets_card (m : ℕ) (R : Finset G) :
    (nextSets m R).card ≤ m^3 := by
  unfold nextSets
  split
  · next h =>
    apply card_image_le.trans
    rw [card_product, card_product, ← mul_assoc, ← pow_two, ← pow_succ]
    exact Nat.pow_le_pow_left h _
  · simp

private theorem nextSets_step {R : Finset G} (hn : R.Nonempty) (hs : R ⊆ A)
    (hm : A.card = m) (hforce : ∀ U, R ⊆ U → ClosedIn A U → A ⊆ U) :
    ∃ U ∈ nextSets m R, R ⊆ U ∧ U ⊆ A ∧ (U = A ∨ R.card < U.card) := by
  rw [nextSets, ite_eq_left ((card_le_card hs).trans_eq hm)]
  by_cases h : ClosedIn A R
  · have he := Subset.antisymm hs (hforce R (Subset.refl _) h)
    obtain ⟨x,hx⟩ := hn
    refine ⟨R,?_,Subset.refl _,hs,Or.inl he⟩
    exact mem_image.mpr ⟨(x,x,x),mem_product.mpr ⟨hx,mem_product.mpr ⟨hx,hx⟩⟩,
      by simpa using insert_eq_of_mem hx⟩
  · unfold ClosedIn at h
    push Not at h
    obtain ⟨x,hx,y,hy,z,hz,ha,hr⟩ := h
    refine ⟨insert (x * (y⁻¹ * z)) R,?_, subset_insert _ _,insert_subset ha hs,Or.inr ?_⟩
    · exact mem_image.mpr ⟨(x,y,z),mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,rfl⟩
    · rw [card_insert_of_notMem hr]
      exact Nat.lt_succ_self _

def chains (m : ℕ) : ℕ → Finset G → Finset (Finset G)
  | 0, R => {R}
  | d+1, R => (nextSets m R).biUnion (chains m d)

private theorem chains_card (m d : ℕ) (R : Finset G) :
    (chains m d R).card ≤ (m^3)^d := by
  induction d generalizing R with
  | zero => simp [chains]
  | succ d ih =>
    rw [chains]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _U ∈ nextSets m R, (m^3)^d := sum_le_sum fun U _ => ih U
      _ = (nextSets m R).card * (m^3)^d := sum_const_nat fun _ _ => rfl
      _ ≤ m^3 * (m^3)^d := Nat.mul_le_mul_right _ (nextSets_card m R)
      _ = _ := (pow_succ' _ _).symm

private theorem chains_mem {R : Finset G} {d : ℕ} (hn : R.Nonempty)
    (hs : R ⊆ A) (hm : A.card = m) (hd : m ≤ R.card + d)
    (hforce : ∀ U, R ⊆ U → ClosedIn A U → A ⊆ U) :
    A ∈ chains m d R := by
  induction d generalizing R with
  | zero =>
    have he := eq_of_subset_of_card_le hs (show A.card ≤ R.card by omega)
    rw [chains, he]
    exact mem_singleton_self _
  | succ d ih =>
    obtain ⟨U,hu,hr,ha,hg⟩ := nextSets_step hn hs hm hforce
    rw [chains]
    refine mem_biUnion.mpr ⟨U,hu,ih (hn.mono hr) ha ?_ ?_⟩
    · rcases hg with rfl | hl <;> omega
    · exact fun V hv => hforce V (hr.trans hv)

/-- A bound for any family of m-sets with the stated seed property in
its own relative ternary closure. The pool Y can be an arbitrary set. -/
theorem count_from_seeds (Y : Finset G) (targets : Finset (Finset G)) (m d : ℕ)
    (h : ∀ A ∈ targets, A ⊆ Y ∧ A.card = m ∧
      ∃ R : Finset G, R.Nonempty ∧ R ⊆ A ∧ R.card ≤ d ∧
        ∀ U, R ⊆ U → ClosedIn A U → A ⊆ U) :
    targets.card ≤ Y.card^d * m^(3*m) := by
  have hs : targets ⊆ (seedPool Y d).biUnion (chains m m) := by
    intro A hA
    obtain ⟨ha,hm,R,hn,hr,hc,hforce⟩ := h A hA
    exact mem_biUnion.mpr ⟨R,seedPool_mem hn (hr.trans ha) hc,
      chains_mem hn hr hm (by omega) hforce⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _R ∈ seedPool Y d, (m^3)^m := sum_le_sum fun R _ => chains_card m m R
    _ = (seedPool Y d).card * (m^3)^m := sum_const_nat fun _ _ => rfl
    _ ≤ Y.card^d * (m^3)^m := Nat.mul_le_mul_right _ (seedPool_card Y d)
    _ = _ := by rw [pow_mul]

/-- Large-component counting with a polynomial factor per target vertex. -/
theorem count_sharp (Y : Finset G) (m k u : ℕ) (hm : 0 < m)
    (h : ∀ A ∈ batch Y m k, Large A u) :
    (batch Y m k).card ≤ Y.card^(2*u+4*k+1) * m^(3*m) := by
  apply count_from_seeds
  intro A hA
  obtain ⟨ha,he,hk⟩ := mem_batch.mp hA
  refine ⟨ha,he,seeds_of_large (by omega) (k := k) ?_ (h A hA)⟩
  rw [he]
  exact hk

theorem count (Y : Finset G) (m k u : ℕ) (hm : 0 < m)
    (h : ∀ A ∈ batch Y m k, Large A u) :
    (batch Y m k).card ≤ Y.card^(2*u+4*k+1) * (2*m)^(3*m) :=
  (count_sharp Y m k u hm h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end Ramsey.Tree
