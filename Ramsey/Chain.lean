module

public import Ramsey.Index
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# A short extension at a prescribed order threshold

Every nontrivial permutation group contains a maximal proper subgroup
of index at most the permutation degree. Choose a moved point and take
a maximal proper subgroup containing its stabilizer. Applying this fact
to a subgroup H minimal above the order threshold t expresses H as a
one-generator extension of a group smaller than t. Its index in the
original group and the new relative index are controlled separately.
-/

namespace Ramsey.Model
open Finset Subgroup MulAction
open scoped Classical
set_option autoImplicit false

theorem generators (F : Type) [Group F] [Fintype F] {a : ℕ} (h : Nat.card F ≤ 2^a) :
    ∃ g : Fin a → F, Subgroup.closure (Set.range g) = ⊤ := by
  have he : Nat.card F < 2^(a+1) := by
    rw [pow_succ]
    have : 0 < 2^a := pow_pos (by decide) _
    omega
  obtain ⟨T, ht, hT⟩ := Ramsey.Kernels.many_generators (⊤ : Subgroup F) a he
  have hpos : 0 < T.card := by
    by_contra! hn
    have hz : T.card = 0 := by omega
    rw [hz, mul_zero] at ht
    exact (pow_pos Nat.card_pos _).not_ge ht
  obtain ⟨g,hg⟩ := card_pos.mp hpos
  exact ⟨g,hT g hg⟩

private theorem larger {F : Type} [Group F] [Fintype F] {U V : Subgroup F}
    (h : U < V) : Nat.card U < Nat.card V := by
  have e : ∀ A : Subgroup F, Nat.card A = (A : Set F).toFinset.card := by
    intro A
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    rfl
  rw [e U, e V]
  exact Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr
    (SetLike.coe_ssubset_coe.mpr h))

private theorem max_proper {F : Type} [Group F] [Fintype F]
    (S : Subgroup F) (hS : S ≠ ⊤) :
    ∃ K : Subgroup F, K ≠ ⊤ ∧ K.index ≤ S.index ∧
      ∃ g : Fin 1 → F, Subgroup.closure (Set.range K.subtype ∪ Set.range g) = ⊤ := by
  classical
  let : Finite (Subgroup F) := Finite.of_injective
    (fun H : Subgroup F => (H : Set F)) (fun _ _ e => SetLike.coe_injective e)
  let : Fintype (Subgroup F) := Fintype.ofFinite _
  let T := univ.filter fun H : Subgroup F => S ≤ H ∧ H ≠ ⊤
  have hs : S ∈ T := mem_filter.mpr ⟨mem_univ _, le_rfl, hS⟩
  obtain ⟨K,hK,hmax⟩ := exists_max_image T (fun J : Subgroup F => Nat.card J) ⟨S,hs⟩
  obtain ⟨hsk,hkt⟩ := (mem_filter.mp hK).2
  refine ⟨K, hkt, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := K))
    rw [K.card_mul_index, ← S.card_mul_index]
    exact Nat.mul_le_mul_right _ (hmax S hs)
  · have out : ∃ y : F, y ∉ K := by
      by_contra! hn
      exact hkt (K.eq_top_iff'.mpr hn)
    obtain ⟨y,hy⟩ := out
    let g : Fin 1 → F := fun _ => y
    let V := Subgroup.closure (Set.range K.subtype ∪ Set.range g)
    have hk : K < V := by
      refine lt_of_le_not_ge (fun z hz => Subgroup.subset_closure
        (Or.inl (Set.mem_range.mpr ⟨⟨z,hz⟩, rfl⟩))) ?_
      exact fun e => hy (e (Subgroup.subset_closure (Or.inr (Set.mem_range.mpr ⟨0,rfl⟩))))
    refine ⟨g, ?_⟩
    change V = ⊤
    by_contra hn
    exact (larger hk).not_ge (hmax V (mem_filter.mpr
      ⟨mem_univ _, hsk.trans hk.le, hn⟩))

theorem small_index_step {n : ℕ} {F : Type} [Group F] [Fintype F]
    (ρ : F →* Equiv.Perm (Fin n)) (hinj : Function.Injective ρ) (hf : 2 ≤ Nat.card F) :
    ∃ K : Subgroup F, K ≠ ⊤ ∧ K.index ≤ n ∧
      ∃ g : Fin 1 → F, Subgroup.closure (Set.range K.subtype ∪ Set.range g) = ⊤ := by
  let : MulAction F (Fin n) := MulAction.compHom (Fin n) ρ
  have moved : ∃ x : Fin n, stabilizer F x ≠ ⊤ := by
    by_contra! hm
    have one (f : F) : f = 1 := by
      apply hinj
      rw [map_one]
      apply Equiv.Perm.ext
      intro x
      have h : f ∈ stabilizer F x := by rw [hm x]; exact Subgroup.mem_top _
      exact mem_stabilizer_iff.mp h
    have c : Nat.card F ≤ Nat.card Unit := Nat.card_le_card_of_injective (fun _ => ())
      (fun a b _ => (one a).trans (one b).symm)
    have bad : 2 ≤ 1 := by simpa using hf.trans c
    omega
  obtain ⟨x,hx⟩ := moved
  obtain ⟨K,hk,hidx,gen⟩ := max_proper (stabilizer F x) hx
  refine ⟨K,hk,hidx.trans ?_,gen⟩
  rw [index_stabilizer]
  simpa using (orbit F x).ncard_le_card

theorem split {n t a B : ℕ} (F : Subgroup (Equiv.Perm (Fin n)))
    (ht : 2 ≤ t) (ha : B ≤ 2^a) (hF : Nat.card F ≤ B) (hl : t ≤ Nat.card F) :
    ∃ H : Subgroup F, ∃ K : Subgroup H,
      Nat.card H ≤ B ∧ t ≤ Nat.card H ∧ H.index ≤ B/t ∧ Nat.card K ≤ t ∧
      K.index ≤ n ∧
      (∃ g : Fin 1 → H, Subgroup.closure (Set.range K.subtype ∪ Set.range g) = ⊤) ∧
      (∃ g : Fin a → F, Subgroup.closure (Set.range g) = ⊤) := by
  classical
  have he : ∃ m, ∃ H : Subgroup F, Nat.card H = m ∧ t ≤ m := by
    refine ⟨Nat.card F, ⊤, ?_, hl⟩
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  obtain ⟨H,hcard,hmin⟩ := Nat.find_spec he
  have hH : t ≤ Nat.card H := hcard.symm ▸ hmin
  let ρ := F.subtype.comp H.subtype
  have hinj : Function.Injective ρ := F.subtype_injective.comp H.subtype_injective
  obtain ⟨K,hk,hidx,hg⟩ := small_index_step ρ hinj (ht.trans hH)
  refine ⟨H,K,(Nat.card_le_card_of_injective H.subtype H.subtype_injective).trans hF,
    hH, ?_, ?_, hidx,hg,generators F (hF.trans ha)⟩
  · rw [Nat.le_div_iff_mul_le (by omega : 0 < t), mul_comm]
    exact (Nat.mul_le_mul_right _ hH).trans (H.card_mul_index.trans_le hF)
  · have hlt := larger (lt_top_iff_ne_top.mpr hk)
    rw [show Nat.card (⊤ : Subgroup H) = Nat.card H from
      Nat.card_congr Subgroup.topEquiv.toEquiv] at hlt
    by_contra! hmore
    have hlow : Nat.find he ≤ Nat.card K := Nat.find_min' he
      ⟨K.map H.subtype, (Nat.card_congr
        (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm, hmore.le⟩
    omega

end Ramsey.Model
