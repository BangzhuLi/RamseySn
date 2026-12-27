module

public import Ramsey.Words
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# From subgroup indices to kernels in a symmetric group

If a finite group F has at most b^v subgroups of each index v, then the
number of actions on n labelled letters is at most (n |F| b)^n.
Choose one root per orbit and a transporter to each point. The stabilizer
of a root in an orbit of size v costs v symbols in an alphabet of size b.
Store one symbol at each point of the orbit. This avoids an extra factor
of log v in the number of bits.

This module takes the index bound and the number of abstract group types
as hypotheses. It does not assume a bound on permutation representations.
-/

namespace Ramsey.Kernels

open Finset MulAction
open scoped Classical
set_option autoImplicit false

variable {F α : Type*} [Group F] [Fintype F] [Fintype α] {b : ℕ}

/-- Number of subgroups of each fixed index in an abstract group. -/
def IndexBound (F : Type*) [Group F] (b : ℕ) : Prop :=
  ∀ v : ℕ, Nat.card {H : Subgroup F // H.index = v} ≤ b ^ v

private theorem index_code (h : IndexBound F b) (U : Set α) :
    Nonempty ({H : Subgroup F // H.index = U.ncard} ↪ (U → Fin b)) := by
  classical
  let : Finite (Subgroup F) := Finite.of_injective
    (fun H : Subgroup F => (H : Set F)) (fun _ _ e => SetLike.coe_injective e)
  let := Fintype.ofFinite {H : Subgroup F // H.index = U.ncard}
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact h _

def fiber (root : α → α) (z : α) : Set α := {x | root x = z}

abbrev Record (F α : Type*) (b : ℕ) :=
  (α → α) × (α → F) × (α → Fin b)

abbrev Encoder (F α : Type*) [Group F] (b : ℕ) :=
  ∀ U : Set α, {H : Subgroup F // H.index = U.ncard} ↪ (U → Fin b)

def reads (E : Encoder F α b) (c : Record F α b) (g : F) (x y : α) : Prop :=
  c.1 x = c.1 y ∧
    ∃ H : {H : Subgroup F // H.index = (fiber c.1 (c.1 x)).ncard},
      (∀ u : fiber c.1 (c.1 x), c.2.2 u.val = E _ H u) ∧
      (c.2.1 y)⁻¹ * g * c.2.1 x ∈ H.val

omit [Fintype F] [Fintype α] in
private theorem choose_roots [MulAction F α] :
    ∃ root : α → α, (∀ x, root x ∈ orbit F x) ∧
      ∀ x y, root x = root y ↔ x ∈ orbit F y := by
  classical
  let chooseRoot (U : Set α) (h : U.Nonempty) := Classical.choose h
  let root (x : α) := chooseRoot (orbit F x) ⟨x,mem_orbit_self x⟩
  have hr (x : α) : root x ∈ orbit F x :=
    Classical.choose_spec (show (orbit F x).Nonempty from ⟨x,mem_orbit_self x⟩)
  refine ⟨root,hr,?_⟩
  intro x y
  constructor
  · intro e
    apply orbit_eq_iff.mp
    exact (orbit_eq_iff.mpr (hr x)).symm.trans
      ((congrArg (orbit F) e).trans (orbit_eq_iff.mpr (hr y)))
  · intro h
    have hh := orbit_eq_iff.mpr h
    unfold root
    congr 1

omit [Fintype F] [Fintype α] in
private theorem read_action (E : Encoder F α b) (ρ : F →* Equiv.Perm α) :
    ∃ c : Record F α b, ∀ g x y, ρ g x = y ↔ reads E c g x y := by
  classical
  let : MulAction F α := MulAction.compHom α ρ
  obtain ⟨root,hr,he⟩ := choose_roots (F := F) (α := α)
  have reps (x : α) : ∃ g : F, g • root x = x :=
    mem_orbit_iff.mp (mem_orbit_symm.mp (hr x))
  let d (x : α) := Classical.choose (reps x)
  have hd (x : α) : d x • root x = x := Classical.choose_spec (reps x)
  have idx (z : α) (hz : (fiber root z).Nonempty) :
      (stabilizer F z).index = (fiber root z).ncard := by
    obtain ⟨x,hx⟩ := hz
    change root x = z at hx
    subst z
    have eq : fiber root (root x) = orbit F x := Set.ext (fun y => he y x)
    rw [index_stabilizer, orbit_eq_iff.mpr (hr x), eq]
  let code (z : α) (y : fiber root z) :=
    E _ ⟨stabilizer F z,idx z ⟨y.val,y.property⟩⟩ y
  let sym (x : α) := code (root x) ⟨x,rfl⟩
  have hs (z : α) (y : fiber root z) : sym y.val = code z y := by
    obtain ⟨u,hu⟩ := y
    change root u = z at hu
    subst z
    rfl
  refine ⟨(root,d,sym),?_⟩
  intro g x y
  let H : {H : Subgroup F // H.index = (fiber root (root x)).ncard} :=
    ⟨stabilizer F (root x),idx _ ⟨x,rfl⟩⟩
  have key (e : root x = root y) :
      (d y)⁻¹ * g * d x ∈ H.val ↔ ρ g x = y := by
    change (d y)⁻¹ * g * d x ∈ stabilizer F (root x) ↔ g • x = y
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hd, inv_smul_eq_iff, e, hd]
  constructor
  · intro h
    have e : root x = root y := (he x y).mpr (mem_orbit_symm.mp
      (mem_orbit_iff.mpr ⟨g,h⟩))
    exact ⟨e,H,hs _,(key e).mpr h⟩
  · rintro ⟨e,J,hu,hg⟩
    have hj : J = H := by
      apply (E _).injective
      funext y'
      exact (hu y').symm.trans (hs _ y')
    subst J
    exact (key e).mp hg

/-- Every labelled action is determined by n root labels, n transporters
and n symbols for the stabilizers. This includes actions with nontrivial
kernel and actions on the empty set. -/
theorem actions_le (h : IndexBound F b) (α : Type*) [Fintype α] :
    Nat.card (F →* Equiv.Perm α) ≤
      (Fintype.card α * Fintype.card F * b) ^ Fintype.card α := by
  classical
  let E : Encoder F α b := fun U => Classical.choice (index_code h U)
  let recode (ρ : F →* Equiv.Perm α) := Classical.choose (read_action E ρ)
  have hi : Function.Injective recode := by
    intro ρ ψ e
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro x
    have h1 : reads E (recode ρ) g x (ρ g x) :=
      (Classical.choose_spec (read_action E ρ) _ _ _).mp rfl
    rw [e] at h1
    exact ((Classical.choose_spec (read_action E ψ) _ _ _).mpr h1).symm
  refine (Nat.card_le_card_of_injective recode hi).trans_eq ?_
  simp only [Record, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, mul_pow, mul_assoc]


/-- A single abstract group contributes at most as many kernel candidates
as it has labelled actions. Nonfaithful actions are harmless overcounting. -/
theorem images_le (h : IndexBound F b) (α : Type*) [Fintype α] :
    ∃ T : Finset (Subgroup (Equiv.Perm α)),
       T.card ≤ (Fintype.card α * Fintype.card F * b) ^ Fintype.card α ∧
       ∀ H : Subgroup (Equiv.Perm α), Nonempty (F ≃* H) → H ∈ T := by
  classical
  let : Fintype (F →* Equiv.Perm α) := Fintype.ofInjective
    (fun ρ : F →* Equiv.Perm α => (ρ : F → Equiv.Perm α))
    (fun _ _ e => MonoidHom.ext (congrFun e))
  refine ⟨univ.image (fun ρ : F →* Equiv.Perm α => ρ.range),?_,?_⟩
  · apply card_image_le.trans
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact actions_le h α
  · rintro H ⟨e⟩
    let ρ := H.subtype.comp e.toMonoidHom
    refine mem_image.mpr ⟨ρ,mem_univ _,?_⟩
    ext y
    rw [MonoidHom.mem_range]
    constructor
    · rintro ⟨g,rfl⟩
      exact (e g).property
    · intro hy
      obtain ⟨g,hg⟩ := e.surjective ⟨y,hy⟩
      exact ⟨g,congrArg Subtype.val hg⟩

variable {ι : Type*} [Fintype ι] {B : ℕ}

/-- Turn a list of abstract finite groups into a list of all possible small
subgroups of the symmetric group. The first hypothesis concerns group
types and the second only counts subgroups by index inside those types. -/
theorem kernel_pool (α : Type*) [Fintype α]
    (models : ι → Type*) [∀ i, Group (models i)] [∀ i, Fintype (models i)]
    (types : ∀ H : Subgroup (Equiv.Perm α), Nat.card H ≤ B →
      ∃ i, Nonempty (models i ≃* H))
    (index : ∀ i, IndexBound (models i) b)
    (sizes : ∀ i, Fintype.card (models i) ≤ B) :
    ∃ kernels : Finset (Subgroup (Equiv.Perm α)),
      Ramsey.Words.CoversKernels kernels B ∧
      kernels.card ≤ Fintype.card ι * (Fintype.card α * B * b)^Fintype.card α := by
  classical
  let sets (i : ι) := Classical.choose (images_le (index i) α)
  have hs (i : ι) : (sets i).card ≤ (Fintype.card α * B * b) ^ Fintype.card α :=
    (Classical.choose_spec (images_le (index i) α)).1.trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sizes i))) _)
  refine ⟨univ.biUnion sets,?_,?_⟩
  · intro H T hsub hT
    have bound : Nat.card H ≤ B := by
      let f (x : H) : ↥T := ⟨x.val,hsub x.property⟩
      have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : ↥T => t.val) e)
      apply (Nat.card_le_card_of_injective f hi).trans
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact hT
    obtain ⟨i,e⟩ := types H bound
    exact mem_biUnion.mpr ⟨i,mem_univ _,(Classical.choose_spec (images_le (index i) α)).2 H e⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ : ι, (Fintype.card α * B * b)^Fintype.card α :=
        sum_le_sum (fun i _ => hs i)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_univ]


open Ramsey.Words Ramsey.Growth

/-- Finite form of the public-set step in S_n. Apart from the explicit
word-box input, the only hypotheses concern abstract group models of
bounded order and their subgroups of each index. -/
theorem public_errors (n K rank mult : ℕ)
    (models : ι → Type*) [∀ i, Group (models i)] [∀ i, Fintype (models i)]
    (types : ∀ H : Subgroup (Equiv.Perm (Fin n)), Nat.card H ≤ B →
      ∃ i, Nonempty (models i ≃* H))
    (index : ∀ i, IndexBound (models i) b)
    (sizes : ∀ i, Fintype.card (models i) ≤ B)
    (hstruct : StructureInput (Equiv.Perm (Fin n)) (129*K^10) rank mult)
    (hK : 0 < K) :
    ∃ poolD : Finset (Finset (Equiv.Perm (Fin n))),
      poolD.card ≤ (rank+1) * (Fintype.card ι * (n*B*b)^n *
        (Nat.factorial n * (B+1))^rank) ∧
      (∀ D ∈ poolD, D.card ≤ B^2) ∧
      ∀ A : Finset (Equiv.Perm (Fin n)), 0 < A.card →
        (delta A).card ≤ K*A.card → 256*K^15*A.card ≤ B →
        ∃ D ∈ poolD, ∃ rep : ↥A → ↥A, (∀ a, rep (rep a) = rep a) ∧
          (univ.image rep).card ≤ 4*K^3*mult ∧
          ∀ a, a.val * (rep a).val⁻¹ ∈ D := by
  obtain ⟨kernels,hcover,hcard⟩ := kernel_pool (Fin n) models types index sizes
  rw [Fintype.card_fin] at hcard
  refine ⟨errorPool kernels rank B,?_,fun _ h => errorPool_size h,?_⟩
  · apply (errorPool_card kernels rank B).trans
    rw [Fintype.card_perm,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)
  · intro A ha hs hm
    exact small_doubling_partition hstruct hcover A ha hK hs hm

end Ramsey.Kernels
