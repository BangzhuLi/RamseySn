module

public import Ramsey.Index

@[expose] public section

/-! Counting the action on cosets, offsets of old generators and images
of coset representatives under the new generators. -/
namespace Ramsey.Model
open Ramsey.Kernels

abbrev LiftCode (M : Type) [Group M] (v a b : ℕ) :=
  (M →* Equiv.Perm (Fin v)) × (Fin a → Fin v → M) × (Fin b → Fin v → (Fin v × M))

theorem finite_lift_code (M : Type) [Group M] [Finite M] (v a b : ℕ) :
    Finite (LiftCode M v a b) := by
  let _ : Finite (M →* Equiv.Perm (Fin v)) := Finite.of_injective
    (fun ρ : M →* Equiv.Perm (Fin v) => (ρ : M → Equiv.Perm (Fin v)))
    (fun _ _ e => MonoidHom.ext (congrFun e))
  unfold LiftCode
  infer_instance

theorem lift_card {M : Type} [Group M] [Fintype M] {v r a b t : ℕ}
    (hm : Nat.card M ≤ t) (hv : v ≤ r) (hr : 0 < r) (ht : 0 < t) :
    Nat.card (LiftCode M v a b) ≤ (r*t*t)^r * t^(r*a) * (r*t)^(r*b) := by
  classical
  let _ : Fintype (M →* Equiv.Perm (Fin v)) := Fintype.ofInjective
    (fun ρ : M →* Equiv.Perm (Fin v) => (ρ : M → Equiv.Perm (Fin v)))
    (fun _ _ e => MonoidHom.ext (congrFun e))
  have hm' := (Nat.card_eq_fintype_card (α := M)).symm.trans_le hm
  have hact : Fintype.card (M →* Equiv.Perm (Fin v)) ≤ (r*t*t)^r := by
    have ha := actions_le (index_bound_of_card_le hm') (Fin v)
    rw [Fintype.card_fin, Nat.card_eq_fintype_card] at ha
    refine ha.trans ?_
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right t (Nat.mul_le_mul hv hm')) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos hr ht) ht) hv)
  unfold LiftCode
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ←pow_mul]
  rw [← mul_assoc]
  refine Nat.mul_le_mul (Nat.mul_le_mul hact ?_) ?_
  · exact (Nat.pow_le_pow_left hm' _).trans
      (Nat.pow_le_pow_right ht (Nat.mul_le_mul_right a hv))
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hv hm') _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos hr ht) (Nat.mul_le_mul_right b hv))

end Ramsey.Model
