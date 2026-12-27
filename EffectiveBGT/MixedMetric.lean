module
public import EffectiveBGT.MixedLaw

/-! Expectations of vectors and continuity of the coordinate operations. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Classical

variable {X Y ι : Type} [Fintype ι]

theorem len_scale (t : ℝ) (p : 0 ≤ t) (v : ι → ℝ) :
    len (t • v) = t*len v := by rw [len_smul,abs_of_nonneg p]

theorem len_affine (a b : ℝ) (p : 0 ≤ a) (q : 0 ≤ b) (v w : ι → ℝ) :
    len (a • v + b • w) ≤ a*len v + b*len w := by
  apply (len_add _ _).trans
  rw [len_scale _ p,len_scale _ q]

theorem len_sq_congr {f g : ι → ℝ} (e : ∀ i, f i ^ 2 = g i ^ 2) :
    len f ^ 2 = len g ^ 2 := by rw [len_sq,len_sq]; exact sum_congr rfl fun _ _ => e _

theorem len_cont [TopologicalSpace X] {f : X → ι → ℝ} (hf : Continuous f) :
    Continuous (fun x => len (f x)) :=
  (continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp hf).pow 2)).sqrt

omit [Fintype ι] in
theorem val_cont [TopologicalSpace X] {f : X → ι → ℝ} (hf : Continuous f) (i : ι) :
    Continuous (fun x => f x i) := (continuous_apply i).comp hf

theorem shift_cont [TopologicalSpace X] [DecidableEq ι] {f : X → ι → ℝ} (hf : Continuous f)
    (σ : Equiv.Perm ι) : Continuous (fun x => shift σ *ᵥ f x) := by
  apply continuous_pi
  intro i
  simp only [Local.Paths.shift_apply]
  exact val_cont hf _

namespace Law
variable (P : Law X)

omit [Fintype ι] in
theorem mean_const (v : ι → ℝ) : P.meanVec (fun _ => v) = v :=
  funext fun _ => P.const _

omit [Fintype ι] in
theorem mean_add (f g : X → ι → ℝ) :
    P.meanVec (fun x => f x + g x) = P.meanVec f + P.meanVec g :=
  funext fun _ => P.add _ _

omit [Fintype ι] in
theorem mean_sub (f g : X → ι → ℝ) :
    P.meanVec (fun x => f x - g x) = P.meanVec f - P.meanVec g :=
  funext fun _ => P.sub _ _

omit [Fintype ι] in
theorem mean_smul (t : ℝ) (f : X → ι → ℝ) :
    P.meanVec (fun x => t • f x) = t • P.meanVec f := funext fun _ => P.mul _ _

omit [Fintype ι] in
theorem mean_congr {f g : X → ι → ℝ} (e : ∀ x ∈ P.dom, f x = g x) :
    P.meanVec f = P.meanVec g := funext fun i => P.congr fun x hx => congrFun (e x hx) i

theorem mean_len_sq (f : X → ι → ℝ) :
    len (P.meanVec f)^2 ≤ P.avg (fun x => len (f x)^2) := by
  simp only [len_sq,normSq,P.sum,meanVec]
  exact sum_le_sum fun _ _ => P.sq_le _

theorem mean_len (f : X → ι → ℝ) : len (P.meanVec f) ≤ P.avg (fun x => len (f x)) := by
  let m := P.meanVec f
  have a : len m ^ 2 ≤ len m * P.avg (fun x => len (f x)) := by
    conv_lhs => rw [← dot_self]
    change m ⬝ᵥ P.meanVec f ≤ _
    rw [P.dot_mean,← P.mul]
    exact P.mono fun _ _ => (le_abs_self _).trans (dot_le _ _)
  rw [sq] at a
  rcases (len_nn m).eq_or_lt with z|p
  · exact z.ge.trans (P.ge fun _ _ => len_nn _)
  exact le_of_mul_le_mul_left a p

theorem len_mean_le {f : X → ι → ℝ} {a : ℝ} (h : ∀ x ∈ P.dom, len (f x) ≤ a) :
    len (P.meanVec f) ≤ a := (P.mean_len f).trans (P.le h)

theorem mean_dot (f : X → ι → ℝ) (v : ι → ℝ) :
    P.meanVec f ⬝ᵥ v = P.avg (fun x => f x ⬝ᵥ v) := by
  rw [dotProduct_comm,P.dot_mean]
  exact P.congr fun _ _ => dotProduct_comm _ _

theorem variance (f : X → ι → ℝ) :
    P.avg (fun x => len (f x-P.meanVec f)^2) =
      P.avg (fun x => len (f x)^2) - len (P.meanVec f)^2 := by
  simp only [len_sub_sq,P.sub,P.add,P.const,P.mul,← P.mean_dot,dot_self]
  ring

omit [Fintype ι] in
theorem mix_mean [DecidableEq X] (Q : Law X) {c : ℝ} (cp : 0 < c) (f : X → ι → ℝ) :
    (P.mix Q c cp).meanVec f = (c+1)⁻¹ • (c • P.meanVec f + Q.meanVec f) := by
  funext i
  simp only [meanVec,mix_avg,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul]

omit [Fintype ι] in
theorem Family.mean [TopologicalSpace X] {P : X → Law Y} (p : Family P)
    {f : X → Y → ι → ℝ} (c : ∀ y, Continuous fun x => f x y) :
    Continuous (fun x => (P x).meanVec (f x)) :=
  continuous_pi fun i => p _ fun y => val_cont (c y) i

end Law
end BGT.Walks
