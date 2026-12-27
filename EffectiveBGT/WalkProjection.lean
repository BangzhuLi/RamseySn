module
public import EffectiveBGT.WalkCut
public import EffectiveBGT.WalkSignal

/-! A low-dimensional projection carrying signal and nearly invariant
under every letter. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
variable {P : Law G} {N : ℕ} {A δ : ℝ} {D : ℕ} {ε : ℝ}

/-- The output of the entropy and spectral estimates. -/
structure Slice (O : Orbit P ι N A δ) (D : ℕ) (ε : ℝ) where
  Q : Matrix ι ι ℝ
  id : Q*Q = Q
  st : star Q = Q
  rank : Q.rank ≤ D^2
  valid : ∀ v, O.Valid (Q *ᵥ v)
  ep : 0 ≤ ε
  comm : ∀ s ∈ P.dom, OpSq (O.U s * Q - Q * O.U s) (ε^2)
  energy : 1 ≤ (D:ℝ)^2 * P.avg (fun s => len (Q *ᵥ O.b s)^2)

namespace Orbit
variable (O : Orbit P ι N A δ)

theorem cut_energy {M : Matrix ι ι ℝ} (h : M.IsHermitian) {t : ℝ}
    (hd : 0 < D) (ht : 0 ≤ t) (hi : t ≤ 2*(D:ℝ)⁻¹) (mass_bd : mass M ≤ 1)
    (signal_bd : 4 ≤ (D:ℝ)*O.signal M) :
    1 ≤ (D:ℝ)^2 * P.avg (fun s => len (projection h t *ᵥ O.b s)^2) := by
  have b : P.avg (fun s => (D:ℝ)*(O.b s ⬝ᵥ M *ᵥ O.b s)) ≤
      P.avg (fun s => (D:ℝ)^2*len (projection h t *ᵥ O.b s)^2 + 3*len (O.b s)^2) :=
    P.mono fun s _ => cut_charge h (Nat.cast_pos.mpr hd) ht hi mass_bd (O.b s)
  rw [P.mul,P.add,P.mul,P.mul,O.energy] at b
  unfold signal at signal_bd
  linarith only [b,signal_bd]

theorem slice_of_signal {l : ℕ} (hl : l ≤ N) (hd : 0 < D)
    (signal_bd : 4 ≤ (D:ℝ)*O.signal (O.M l)) (ep : 0 ≤ ε)
    (tol : ∀ s ∈ P.dom, mass (O.U s * O.M l - O.M l * O.U s) ≤
      ((2*(D:ℝ)^3)⁻¹)^2 * ε^2) :
    Nonempty (Slice O D ε) := by
  have h := O.M_sym l
  have b : ∑ i, h.eigenvalues i ^ 2 ≤ ((1:ℕ):ℝ) := by
    rw [spectral_mass,Nat.cast_one]
    exact O.M_mass _
  obtain ⟨t,lo,hi,sep⟩ := gap _ 1 D (by decide) hd b
  rw [Nat.cast_one,mul_one] at hi
  simp only [Nat.cast_one,mul_one] at sep
  have hp : 0 < (D:ℝ)⁻¹ := by positivity
  have dp : 0 < (2*(D:ℝ)^3)⁻¹ := by positivity
  have ht := le_trans (le_add_of_nonneg_right dp.le) hi
  obtain ⟨B,fac,_⟩ := projection_factor h hp lo
  refine ⟨⟨projection h t,(projection_laws h t).1,(projection_laws h t).2,
    cut_rank h hd lo (O.M_mass _),?_,ep,?_,
    O.cut_energy h hd (hp.le.trans lo) ht (O.M_mass _) signal_bd⟩⟩
  · intro v
    rw [fac,← mulVec_mulVec]
    exact O.valid_M hl _
  · intro s hs
    apply op_of_mass
    exact le_of_mul_le_mul_left ((cut_comm h dp.le sep (O.U s)).trans (tol s hs)) (by positivity)

end Orbit

def Law.Controls (P : Law G) (a : ℝ) : Prop :=
  ∀ f : G → ℝ, (∀ s ∈ P.dom, 0 ≤ f s) → ∀ s ∈ P.dom, f s ≤ a*P.avg f

omit [Group G] [DecidableEq G] in
theorem Law.controls_uniform {S : Finset G} (ne : S.Nonempty) (ha : (S.card:ℝ) ≤ A) :
    (Law.uniform S ne).Controls A := by
  intro f hf s hs
  exact (Law.uniform_le ne f hf hs).trans
    (mul_le_mul_of_nonneg_right ha ((Law.uniform S ne).ge hf))

set_option exponentiation.threshold 5500 in
theorem small_slice {L u m : ℕ} (hm : 0 < m) (eL : L = 2^m) (hu : 1048576 ≤ u)
    (ul : u ≤ L) (sym : P.Symm) (vol : (P.dom^(L^1201)).card ≤ L^u)
    (ctrl : P.Controls L) (W : Orbit P ι (L^1201) L (((L:ℝ)^5000)⁻¹)) :
    Nonempty (Slice W (u^6) (((L:ℝ)^200)⁻¹)) := by
  have up : 0 < u := by omega
  have lp : 0 < L := by omega
  have u4 : 4 ≤ (u:ℝ) := by exact_mod_cast (show 4 ≤ u by omega)
  have ul' : (u:ℝ) ≤ L := by exact_mod_cast ul
  have lo : 4 ≤ (L:ℝ) := u4.trans ul'
  have one : 1 ≤ (L:ℝ) := by linarith
  have hi : 2*L^512 ≤ L^1201 := by
    calc
      _ ≤ L*L^512 := Nat.mul_le_mul_right _ (by omega)
      _ = L^513 := (pow_succ' L 512).symm
      _ ≤ _ := Nat.pow_le_pow_right lp (by decide)
  refine W.slice_of_signal hi (by positivity) ?_ (by positivity) ?_
  · have s := W.signal_lower hm eL hu ul sym vol
    rw [Nat.cast_pow]
    have big : 8 ≤ (u:ℝ)^6 * (1/(u:ℝ)^2)^2 := by
      field_simp
      nlinarith
    linarith only [big,mul_lt_mul_of_pos_left s (show 0 < (u:ℝ)^6 by positivity)]
  intro s hs
  let l := 2*L^512
  let f := fun x => mass (W.U x * W.M l - W.M l * W.U x)
  have bound := W.M_comm (l := l) (by omega)
  change (l:ℝ)*P.avg f ≤ 2 at bound
  have ll : 0 < (l:ℝ) := by unfold l; positivity
  have cap : f s ≤ (L:ℝ)*(2/(l:ℝ)) := by
    apply le_trans (ctrl f (by intro x _; unfold f mass; positivity) s hs)
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ll).mpr (by rwa [mul_comm])) (by positivity)
  refine le_trans cap ?_
  unfold l
  push_cast
  field_simp
  calc
    _ ≤ (L:ℝ)*L^36 := by gcongr; linarith only [lo]
    _ = (L:ℝ)^37 := by ring
    _ ≤ _ := pow_le_pow_right₀ one (by decide)

end BGT.Walks
