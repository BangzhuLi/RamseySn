module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Transversal coordinates and the rigidity of a labelled regular action. -/
namespace Ramsey.Model

theorem coordinates {M F : Type} [Group M] [Group F] [Fintype F]
    (i : M →* F) (hi : Function.Injective i) :
    ∃ e : (Fin i.range.index × M) ≃ F, ∀ b x, e (b,x) = e (b,1) * i x := by
  classical
  let _ : Fintype (F ⧸ i.range) := Fintype.ofFinite _
  let lab : (F ⧸ i.range) ≃ Fin i.range.index :=
    Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  let t (b : Fin i.range.index) : F := (lab.symm b).out
  have rt (b) : (QuotientGroup.mk (t b) : F ⧸ i.range) = lab.symm b :=
    Quotient.out_eq _
  let f (a : Fin i.range.index × M) := t a.1 * i a.2
  have hf (a) : (QuotientGroup.mk (f a) : F ⧸ i.range) = lab.symm a.1 := by
    rw [← rt]
    symm
    apply QuotientGroup.eq.mpr
    exact MonoidHom.mem_range.mpr ⟨a.2, by simp [f]⟩
  have hinj : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    have e := hf (b,x)
    rw [h, hf] at e
    have hcb : c = b := lab.symm.injective e
    subst c
    exact Prod.ext rfl (hi (mul_left_cancel (show t b * i x = t b * i y from h)))
  have hsur : Function.Surjective f := by
    intro a
    let b := lab (QuotientGroup.mk a)
    have e : (QuotientGroup.mk (t b) : F ⧸ i.range) = QuotientGroup.mk a := by
      rw [rt]
      exact lab.symm_apply_apply _
    obtain ⟨x,hx⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp e)
    exact ⟨(b,x),by simp [f,hx]⟩
  refine ⟨Equiv.ofBijective f ⟨hinj,hsur⟩, ?_⟩
  intro b x
  change t b * i x = t b * i 1 * i x
  rw [map_one, mul_one]

theorem rigidity {F G ι : Type} [Group F] [Group G] (x : ι → F) (y : ι → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (e : F ≃ G)
    (he : ∀ j f, e (x j * f) = y j * e f) : Nonempty (F ≃* G) := by
  have act (u : F) : ∃ z : G, ∀ f : F, e (u * f) = z * e f := by
    have hu : u ∈ Subgroup.closure (Set.range x) := by rw [hx]; exact Subgroup.mem_top _
    induction hu using Subgroup.closure_induction with
    | mem u h => obtain ⟨j,rfl⟩ := h; exact ⟨_,he j⟩
    | one => exact ⟨1,by simp⟩
    | mul u v _ _ hu hv =>
      obtain ⟨z,hz⟩ := hu
      obtain ⟨t,ht⟩ := hv
      exact ⟨z*t,fun f => by rw [mul_assoc,hz,ht,mul_assoc]⟩
    | inv u _ hu =>
      obtain ⟨z,hz⟩ := hu
      refine ⟨z⁻¹, fun f => ?_⟩
      apply mul_left_cancel (a := z)
      rw [←hz,mul_inv_cancel_left,mul_inv_cancel_left]
  refine ⟨⟨e.trans (Equiv.mulRight (e 1)⁻¹), ?_⟩⟩
  intro a b
  change e (a*b) * (e 1)⁻¹ = (e a * (e 1)⁻¹) * (e b * (e 1)⁻¹)
  obtain ⟨z,hz⟩ := act a
  have h1 : e a = z * e 1 := by simpa using hz 1
  rw [hz, h1, mul_inv_cancel_right, mul_assoc]

theorem range_index {M F : Type} [Group M] [Group F] {H : Subgroup F} (e : M ≃* H) :
    (H.subtype.comp e.toMonoidHom).range = H := by
  apply Subgroup.ext
  intro a
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact (e x).property
  · intro ha
    obtain ⟨x,hx⟩ := e.surjective ⟨a,ha⟩
    exact ⟨x,congrArg Subtype.val hx⟩

end Ramsey.Model
