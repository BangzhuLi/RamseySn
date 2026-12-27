module

public import Ramsey.Translate
public import Ramsey.IndexCodes
public import Ramsey.LiftCard
public import Ramsey.Chain

@[expose] public section

/-!
# Extending an abstract group by a few generators

A transversal identifies the larger group F with the product of a coset
index and an element of M. On the indices, all of M acts through one
permutation representation. For each generator of M it then suffices
to give one element of M on each coset. Each additional generator of
F costs one index and one element of M per coset. No normality is used.
-/

namespace Ramsey.Model

open Finset Subgroup
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {M F G : Type} [Group M] [Group F] [Group G]
variable {v r a b t : ℕ}

structure Frame (M F : Type) [Group M] [Group F] (v b : ℕ) where
  i : M →* F
  e : (Fin v × M) ≃ F
  he : ∀ j x, e (j,x) = e (j,1) * i x
  y : Fin b → F
  hy : closure (Set.range i ∪ Set.range y) = ⊤

namespace Frame

variable (P : Frame M F v b)

def move (g : F) (j : Fin v) := P.e.symm (g * P.e (j,1))

theorem move_full (g : F) (j : Fin v) (m : M) :
    P.e.symm (g * P.e (j,m)) = ((P.move g j).1,(P.move g j).2 * m) := by
  have h := P.e.apply_symm_apply (g * P.e (j,1))
  change P.e (P.move g j) = g * P.e (j,1) at h
  have h' := P.he (P.move g j).1 (P.move g j).2
  rw [Prod.mk.eta] at h'
  apply P.e.injective
  rw [P.e.apply_symm_apply, P.he _ (_ * _), map_mul, ← mul_assoc, ← h', h,
      mul_assoc, ← P.he]

def first (g : F) (j : Fin v) := (P.move g j).1

theorem first_mul (g h : F) (j : Fin v) :
    P.first (g*h) j = P.first g (P.first h j) := by
  change (P.e.symm (g*h*P.e (j,1))).1 = _
  rw [mul_assoc]
  have he : P.e (P.move h j) = h * P.e (j,1) := P.e.apply_symm_apply _
  rw [← he]
  have hm := congrArg Prod.fst (P.move_full g (P.move h j).1 (P.move h j).2)
  exact hm

theorem first_one (j : Fin v) : P.first 1 j = j := by simp [first,move]

def action : M →* Equiv.Perm (Fin v) :=
  MonoidHom.mk' (fun x =>
    { toFun := P.first (P.i x)
      invFun := P.first (P.i x)⁻¹
      left_inv := fun j => by rw [← first_mul, inv_mul_cancel, first_one]
      right_inv := fun j => by rw [← first_mul, mul_inv_cancel, first_one] })
    (fun x y => by
      apply Equiv.ext
      intro j
      change P.first (P.i (x*y)) j = P.first (P.i x) (P.first (P.i y) j)
      rw [map_mul, first_mul])

def encode (x : Fin a → M) : LiftCode M v a b :=
  (P.action, (fun z j => (P.move (P.i (x z)) j).2), (fun z j => P.move (P.y z) j))

def gens (x : Fin a → M) : Fin a ⊕ Fin b → F := Sum.elim (P.i ∘ x) P.y

theorem gens_generate (x : Fin a → M) (hx : closure (Set.range x) = ⊤) :
    closure (Set.range (P.gens x)) = ⊤ := by
  let U := closure (Set.range (P.gens x))
  have hc : closure (Set.range x) ≤ U.comap P.i := by
    apply (closure_le _).mpr
    rintro _ ⟨z,rfl⟩
    exact (show P.i (x z) ∈ U from subset_closure ⟨Sum.inl z,rfl⟩)
  apply top_unique
  rw [← P.hy]
  apply (closure_le _).mpr
  rintro _ (⟨m,rfl⟩|⟨z,rfl⟩)
  · exact hc (show m ∈ closure (Set.range x) by rw [hx]; exact mem_top _)
  · exact subset_closure ⟨Sum.inr z,rfl⟩

theorem identifies (Q : Frame M G v b) (x : Fin a → M)
    (hx : closure (Set.range x) = ⊤) (he : P.encode x = Q.encode x) :
    Nonempty (F ≃* G) := by
  have hm (z : Fin a ⊕ Fin b) (j : Fin v) :
      P.move (P.gens x z) j = Q.move (Q.gens x z) j := by
    cases z with
    | inl z =>
      apply Prod.ext
      · exact congrArg (fun c : LiftCode M v a b => c.1 (x z) j) he
      · exact congrArg (fun c : LiftCode M v a b => c.2.1 z j) he
    | inr z => exact congrArg (fun c : LiftCode M v a b => c.2.2 z j) he
  apply rigidity (P.gens x) (Q.gens x) (P.gens_generate x hx) (P.e.symm.trans Q.e)
  intro z f
  obtain ⟨⟨j,m⟩,rfl⟩ := P.e.surjective f
  apply Q.e.symm.injective
  simp only [Equiv.trans_apply, P.e.symm_apply_apply, Q.e.symm_apply_apply]
  rw [P.move_full, Q.move_full, hm]

end Frame

/-- Change the subgroup to an abstract isomorphic model before coding. -/
theorem make_frame [Fintype F] {H : Subgroup F} (e : M ≃* H)
    (hy : ∃ y : Fin b → F, closure (Set.range H.subtype ∪ Set.range y) = ⊤) :
    Nonempty (Frame M F H.index b) := by
  obtain ⟨y,hy⟩ := hy
  let i := H.subtype.comp e.toMonoidHom
  have hi : Function.Injective i := H.subtype_injective.comp e.injective
  have hr : i.range = H := range_index e
  have hh : Set.range i = Set.range H.subtype := by
    ext x
    change (∃ u, i u = x) ↔ (∃ v, H.subtype v = x)
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨e u,rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,rfl⟩ := e.surjective v
      exact ⟨u,rfl⟩
  rw [← hr]
  obtain ⟨p,hp⟩ := coordinates i hi
  exact ⟨⟨i,p,hp,y,by rw [hh]; exact hy⟩⟩

section Pools

variable {I : Type} (O : I → Type) [∀ i, Group (O i)]

private theorem fixed_index [Fintype M] (x : Fin a → M)
    (hx : closure (Set.range x) = ⊤) (b : ℕ)
    (hm : Nat.card M ≤ t) (hv : v ≤ r) (hr : 0 < r) (ht : 0 < t) :
    ∃ Q : Finset I, Q.card ≤ (r*t*t)^r * t^(r*a) * (r*t)^(r*b) ∧
      ∀ i, Nonempty (Frame M (O i) v b) → Represents O Q i := by
  let _ := finite_lift_code M v a b
  let valid (i : I) (c : LiftCode M v a b) :=
    ∃ P : Frame M (O i) v b, P.encode x = c
  have unique : ∀ i j c, valid i c → valid j c → Nonempty (O i ≃* O j) := by
    rintro i j _ ⟨P,rfl⟩ ⟨Q,h⟩
    exact P.identifies Q x hx h.symm
  obtain ⟨Q,hc,hQ⟩ := selectCodes O valid unique
  refine ⟨Q,hc.trans (lift_card hm hv hr ht),?_⟩
  rintro i ⟨P⟩
  exact hQ i _ ⟨P,rfl⟩

/-- Count overgroups of one abstract model at all allowed relative indices. -/
theorem one_model [Fintype M] (b : ℕ)
    (hm : Nat.card M ≤ t) (hr : 0 < r) (ht : 0 < t) (ha : t ≤ 2^a) :
    ∃ Q : Finset I, Q.card ≤ liftCost t r a b ∧
      ∀ i, (∃ v ≤ r, Nonempty (Frame M (O i) v b)) → Represents O Q i := by
  obtain ⟨x,hx⟩ := generators M (hm.trans ha)
  obtain ⟨Q,hq,h⟩ := combineCodes O (range (r+1)) ((r*t*t)^r * t^(r*a) * (r*t)^(r*b))
    (fun v i => Nonempty (Frame M (O i) v b))
    (fun v hv => fixed_index O x hx b hm (Nat.le_of_lt_succ (mem_range.mp hv)) hr ht)
  rw [card_range] at hq
  refine ⟨Q,hq,?_⟩
  rintro i ⟨v,hv,hi⟩
  exact h i ⟨v, mem_range.mpr (Nat.lt_succ_of_le hv), hi⟩

/-- Lift any covering list of subgroup models to a covering list of
overgroup models. In particular b=1 is a single-generator extension. -/
theorem lift_models [∀ i, Fintype (O i)]
    (H : ∀ i, Subgroup (O i)) [∀ i, Fintype (H i)] (P : Finset I) (t r a b : ℕ)
    (ht : 0 < t) (hr : 0 < r) (ha : t ≤ 2^a)
    (sizes : ∀ i, Nat.card (H i) ≤ t) (idx : ∀ i, (H i).index ≤ r)
    (gens : ∀ i, ∃ g : Fin b → O i, closure (Set.range (H i).subtype ∪ Set.range g) = ⊤)
    (models : ∀ i, Represents (fun j => ↥(H j)) P i) :
    ∃ Q : Finset I, Q.card ≤ P.card * liftCost t r a b ∧ ∀ i, Represents O Q i := by
  obtain ⟨Q,hq,h⟩ := combineCodes O P (liftCost t r a b)
    (fun j i => ∃ v ≤ r, Nonempty (Frame (H j) (O i) v b))
    (fun j _ => one_model O b (sizes j) hr ht ha)
  refine ⟨Q,hq,?_⟩
  intro i
  obtain ⟨j,hj,⟨e⟩⟩ := models i
  exact h i ⟨j,hj,(H i).index,idx i,make_frame e (gens i)⟩

end Pools

end
end Ramsey.Model
