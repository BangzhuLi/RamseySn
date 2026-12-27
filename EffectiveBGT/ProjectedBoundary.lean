module
public import EffectiveBGT.ProjectedSlab

/-! Selection of the averaging set. The test set can be much thinner
than the averaging set. Its size does not enter the required precision
of the conjugate-boundary estimate. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise

set_option exponentiation.threshold 5000
set_option maxRecDepth 16384

variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {S T E : Finset (Perm (Window L A))}
  {k i j m n p r u U B J : ℕ}

structure Buffered (L : Local G) (D Z F : Finset G) (k : ℕ) : Prop where
  edge : k^1200*(Z \ D).card ≤ D.card
  tests : ∀ g ∈ F, ∀ m ≤ k^1200, ∃ y ∈ D,
    L.Product (List.replicate m g) y ∧ Around L D Z y ∧ Around L D Z (L.inv y)

theorem Valid.covered (V : Valid h E 200) {K' : Budget}
    (cap : Fintype.card (Window L A) ≤ param K'*(points h E).card) :
    L.Covered K' (points h E) := by
  refine ⟨V.symm,V.domain le_rfl,Or.inr ?_⟩
  intro i hi
  refine ⟨_,(V.power (show i+1 ≤ 200 by omega)).le,?_⟩
  by_cases z : i = 0
  · simp [z,multiplier]
  have kp := param_pos K'
  have bp := branch_pos K'
  have le : param K' ≤ multiplier (param K') (branch K') i := by
    unfold multiplier
    simp only [ite_eq_right z]
    split_ifs
    · exact le_rfl
    · exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · exact (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · exact (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact Nat.le_self_pow z _
  exact_mod_cast (points_le h _).trans (cap.trans (Nat.mul_le_mul_right _ le))

theorem Band.buffer (P : Band h S T k i n)
    (room : 2*200*p ≤ n*k^2500) (large : 4*n+k^1200 ≤ p)
    (edge : k^1200*(points h (slab S T (i+3*200) 1 (4*n+k^1200+p)) \
      points h (slab S T (i+3*200) 1 p)).card ≤ (points h (slab S T (i+3*200) 1 p)).card) :
    Buffered L (points h (slab S T (i+3*200) 1 p))
      (points h (slab S T (i+3*200) 1 (4*n+k^1200+p))) (points h T) k := by
  refine ⟨edge,?_⟩
  intro x hx m hm
  obtain ⟨g,hg,rfl⟩ := mem_points.mp hx
  have act := P.inside room (P.test hg (by omega : m ≤ p))
  refine ⟨_,mem_points.mpr ⟨_,P.test hg (by omega : m ≤ p),rfl⟩,
    P.valid_inner.repeated_product hg hm,P.move room large hg hm,?_⟩
  have b := P.move room large (P.t.inv g hg) hm
  rwa [inv_pow,act.inv_point (by decide) (by decide) (by decide)] at b

theorem Band.shell (P : Band h S T k i n) (vol : Fintype.card (Window L A) ≤ k*(points h S).card)
    {K' : Budget} (eq : param K' = k) :
    ∃ D Z, L.Covered K' D ∧ L.power D 200 ⊆ L.power A 4 ∧ Buffered L D Z (points h T) (param K') := by
  let c := 4*n+k^1200
  let f (a : ℕ) := (a+1)*c
  let M (a : ℕ) := slab S T (i+3*200) 1 (f a)
  let D (a : ℕ) := points h (M a)
  have fm : Monotone f := fun _ _ hab => Nat.mul_le_mul_right _ (Nat.succ_le_succ hab)
  have mono : Monotone D := fun _ _ hab => points_mono h (slab_mono P.s P.t (fm hab))
  have cap (a : ℕ) : Fintype.card (Window L A) ≤ k*(D a).card :=
    vol.trans (Nat.mul_le_mul_left _ (card_le_card (points_mono h (slab_contains P.s P.t _ _))))
  have pos : 0 < (D 0).card := card_pos.mpr ⟨_,points_one h (slab_alpha P.s P.t _ _ _).unit⟩
  have kp : 0 < k := by have := P.k2; omega
  obtain ⟨a,ha,e⟩ := boundary_step mono pos kp ((points_le h (M (k^1201))).trans (cap 0))
  have room := slab_limit P.k2 P.np (fm ha.le)
  have large : c ≤ f a := Nat.le_mul_of_pos_left _ (Nat.succ_pos a)
  have v := P.valid room
  refine ⟨D a,D (a+1),v.covered (eq.symm ▸ cap a),v.power_le le_rfl,?_⟩
  have step : f (a+1) = c+f a := by unfold f; ring
  unfold D M at e ⊢
  rw [step] at e
  rw [step,eq]
  exact P.buffer room large e

end BGT.Root
