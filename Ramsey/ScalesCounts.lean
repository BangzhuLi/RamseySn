module

public import Ramsey.ScalesExternal

@[expose] public section

/-!
# A transfer using two weaker counting estimates

This alternative avoids the full proper-colouring enumeration theorem.
Inside a container we can afford the cost of b/L extra free vertices.
Above the widened cutoff 128·tee n we can pay a logarithmic overhead per
vertex of the target set.
-/

namespace Ramsey.Scales
open Ramsey.Transfer Ramsey.Reduction Ramsey.Kernels Finset
set_option autoImplicit false

/-- The local count for a fixed set of vertices. -/
def LocalEstimate : Prop :=
  ∀ {G : Type} [Group G] [DecidableEq G] (Y : Finset G) (b k L : ℕ),
    1 ≤ k → 1 ≤ L → 64*L^2 ≤ b → b ≤ 2^L →
    (batch Y b k).card ≤ Y.card^(b/L + 512*k*L^2) * (96*k)^b

/-- Weaker global encoding, applied exclusively above the widened cutoff. -/
def GlobalEstimate : Prop :=
  ∃ c : ℕ, ∀ n C j : ℕ, 64 ≤ C * ell n → 1 ≤ C → C ≤ tee n → 128*tee n < j →
    (batch (univ : Finset (Sym n)) (C * ell n) j).card ≤
      n.factorial ^ (c * (j + tee n)) * (2 * (C * ell n))^(3 * (C * ell n))

private theorem log_size {n C : ℕ} (hC : C ≤ tee n) :
    C * ell n < 2^(2 * tee n + 1) := by
  have hc : C ≤ 2^tee n := hC.trans Nat.lt_two_pow_self.le
  have hL : ell n < 2^(tee n+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine (Nat.mul_le_mul_right _ hc).trans_lt ?_
  have h := Nat.mul_lt_mul_of_pos_left hL (Nat.two_pow_pos (tee n))
  rwa [← pow_add, ← add_assoc, ← two_mul] at h

/-- A direct interface for the rooted-tree count. -/
theorem global_of_tree
    (tree : ∀ (G : Type) [Group G] [DecidableEq G] (Y : Finset G) (m k : ℕ),
      64 ≤ m → 1 ≤ k →
      (batch Y m k).card ≤
        Y.card^(2*(10000*(k+Nat.log 2 m+1))+4*k+1) * (2*m)^(3*m)) :
    GlobalEstimate := by
  refine ⟨100000, fun n C j hm hC hc hj => ?_⟩
  have hj' : 1 ≤ j := by omega
  have H := tree (Sym n) univ _ _ hm hj'
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at H
  refine H.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.factorial_pos n) ?_))
  have := Nat.log_lt_of_lt_pow (by omega : C*ell n ≠ 0) (log_size hc)
  omega

private theorem exp_base (a : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, a*k ≤ 2^(k/16) := by
  obtain ⟨N,hN⟩ := polylog (K := 16*(a+1)) (D := 1)
  refine ⟨N, fun k hk => ?_⟩
  have h := hN k hk
  rw [pow_one] at h
  have h1 := Nat.le_mul_of_pos_right a (show 0 < tau k by unfold tau; omega)
  have h2 : a + tau k ≤ k/16 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    nlinarith
  calc
    _ ≤ 2^a * 2^tau k := Nat.mul_le_mul Nat.lt_two_pow_self.le (lt_pow_tau k).le
    _ = 2^(a + tau k) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h2

/-- Width parameter in the local count. -/
def width (t : ℕ) := 960 * t

def Work (n : ℕ) : Prop :=
  64*(width (tee n))^2 ≤ ell n ∧
  15*tee n * (512 * (128 * tee n) * (width (tee n))^2) ≤ ell n

theorem work_eventually : ∃ N : ℕ, ∀ n ≥ N, Work n := by
  obtain ⟨N,h⟩ := polylog (K := 64*960^2) (D := 2)
  obtain ⟨M,g⟩ := polylog (K := 15*512*128*960^2) (D := 4)
  refine ⟨N+M+1, fun n hn => ?_⟩
  have hL := n_le_ell_succ n
  have he : tee n ≤ tau (ell n) := by unfold tee tau; omega
  constructor
  · calc
      _ = 64 * 960^2 * (tee n)^2 := by unfold width; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)).trans (h _ (by omega))
  · calc
      _ = 15*512*128*960^2 * (tee n)^4 := by unfold width; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 4)).trans (g _ (by omega))

private theorem local_bits {n k : ℕ} (hw : Work n) (hk : k ≤ 128 * tee n) (b : ℕ) :
    15*tee n * (b/width (tee n) + 512*k*(width (tee n))^2) ≤ b/64 + ell n := by
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h := Nat.div_mul_le_self b (width (tee n))
    exact le_trans (le_of_eq (by unfold width; ring)) h
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hk))).trans hw.2

private theorem within_containers {n a m j b k : ℕ}
    (loc : LocalEstimate) (hQ : Covers n a m j) (ht : 1 ≤ tee n) (hw : Work n)
    (hb : ell n ≤ b) (hb' : b ≤ 2^width (tee n)) (hk : 1 ≤ k) (hk' : k ≤ 128 * tee n)
    (F : Finset (Finset (Sym n)))
    (hF : ∀ W ∈ F, W.card = b ∧ (diff W).card ≤ k*b ∧
      ∃ A ∈ batch (univ : Finset (Sym n)) m j, W ⊆ A) :
    F.card ≤ 2^(a*j*ell n + (b/64 + ell n)) * (96*k)^b := by
  obtain ⟨Q,hcount,hsize,hcover⟩ := hQ
  have hsub : F ⊆ Q.biUnion (fun Y => batch Y b k) := by
    intro W hW
    obtain ⟨hw, hdiff, A,ha,hWA⟩ := hF W hW
    obtain ⟨Y,hY,hAY⟩ := hcover A ha
    exact mem_biUnion.mpr ⟨Y,hY,mem_batch.mpr ⟨hWA.trans hAY, hw,hdiff⟩⟩
  have hN : n^5 ≤ 2^(15*tee n) := by
    have h1 : n ≤ 2^(tee n + 1) := (n_le_ell_succ n).trans
      (Nat.lt_pow_succ_log_self (by decide) _)
    have h2 := Nat.pow_le_pow_left h1 5
    rw [← Nat.pow_mul] at h2
    exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hlocal : ∀ Y ∈ Q, (batch Y b k).card ≤ 2^(b/64 + ell n) * (96*k)^b := by
    intro Y hY
    refine (loc Y b k (width (tee n)) hk (by unfold width; omega)
      (hw.1.trans hb) hb').trans (Nat.mul_le_mul_right _ ?_)
    exact (Nat.pow_le_pow_left ((hsize Y hY).trans hN) _).trans
      ((Nat.pow_mul _ _ _).symm.le.trans
        (Nat.pow_le_pow_right (by decide) (local_bits hw hk' b)))
  have hu := sum_le_card_nsmul Q (fun Y => (batch Y b k).card) _ hlocal
  rw [nsmul_eq_mul] at hu
  rw [pow_add, Nat.mul_assoc]
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (hu.trans (Nat.mul_le_mul_right _ hcount)))

private theorem absorb {w b x t z : ℕ}
    (hw : 32*(w+t) ≤ z*b) (hz : 1 ≤ z) (hx : x ≤ 2^(z/16)) :
    2^(w + (b/64 + t)) * x^b ≤ 2^(z*b/8) := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx b)).trans ?_
  rw [← Nat.pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h1 : 16*(z/16*b) ≤ z*b := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 := Nat.le_mul_of_pos_left b hz
  omega

private theorem width_ok {n C : ℕ} (ht : 1 ≤ tee n) (hc : C ≤ tee n) :
    C * ell n ≤ 2 ^ width (tee n) :=
  (log_size hc).le.trans (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

private theorem small_estimate {n a u C : ℕ} (loc : LocalEstimate)
    (hQ : Covers n a (C*ell n) u) (hw : Work n)
    (hu : 1 ≤ u) (ht : u*C ≤ tee n) (hc : 32*(a*u+1) ≤ C)
    (hbase : (96*u)*C ≤ 2^(C/16)) :
    (smallPool (Sym n) (C*ell n) (ell n) u).card ≤ 2^(C*ell n/8) := by
  have hC : 1 ≤ C := by omega
  have hct : C ≤ tee n := (Nat.le_mul_of_pos_left _ hu).trans ht
  have hcp := Nat.le_mul_of_pos_left (ell n) hC
  have hloc := within_containers loc hQ (by omega) hw (le_refl _)
    (hcp.trans (width_ok (by omega) hct)) (Nat.mul_pos hu hC) (by omega : u*C ≤ 128*tee n)
    (smallPool (Sym n) (C*ell n) (ell n) u) (by
      intro W hW
      obtain ⟨A,hA,hW⟩ := mem_biUnion.mp hW
      obtain ⟨hsub,hsz⟩ := mem_filter.mp hW
      have hWA := mem_powerset.mp hsub
      refine ⟨hsz,?_,A,hA,hWA⟩
      rw [Nat.mul_assoc]
      exact (card_le_card (diff_mono hWA)).trans (mem_batch.mp hA).2.2)
  rw [mul_assoc] at hbase
  refine hloc.trans (absorb ?_ hC hbase)
  rw [← Nat.succ_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hc

private theorem medium_estimate {n a j C : ℕ} (loc : LocalEstimate)
    (hQ : Covers n a (C*ell n) j) (hw : Work n)
    (hj : 1 ≤ j) (hjt : j ≤ 128*tee n) (ht : C ≤ tee n) (hc : 32*(a+1) ≤ C)
    (hbase : 96*j ≤ 2^(j/16)) :
    (batch (univ : Finset (Sym n)) (C*ell n) j).card ≤ 2^(j*(C*ell n)/8) := by
  have hC : 1 ≤ C := by omega
  have hcp := Nat.le_mul_of_pos_left (ell n) hC
  have hloc := within_containers loc hQ (by omega) hw hcp
    (width_ok (by omega) ht) hj hjt (batch (univ : Finset (Sym n)) (C*ell n) j)
    (fun A hA => ⟨(mem_batch.mp hA).2.1, (mem_batch.mp hA).2.2, A, hA, Subset.rfl⟩)
  refine hloc.trans (absorb ?_ hj hbase)
  calc
    _ ≤ 32 * (a*j*ell n + j*ell n) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hj) _)
    _ = j * (32*(a+1)*ell n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)

private theorem large_estimate {n c j C : ℕ}
    (hglob : (batch (univ : Finset (Sym n)) (C*ell n) j).card ≤
      n.factorial ^ (c*(j+tee n)) * (2*(C*ell n))^(3*(C*ell n)))
    (ht : C ≤ tee n) (ht' : 4 ≤ tee n) (hL : 1 ≤ ell n)
    (hc : 64*c ≤ C) (hj : 128*tee n < j) :
    (batch (univ : Finset (Sym n)) (C*ell n) j).card ≤ 2^(j*(C*ell n)/8) := by
  have hN : n.factorial ≤ 2^(2*ell n) := by
    have hf : n.factorial < 2^(ell n + 1) := Nat.lt_pow_succ_log_self (by decide) _
    exact hf.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hM : 2 * (C*ell n) ≤ 2^(2*tee n+2) := by
    rw [pow_succ' 2 (2*tee n + 1)]
    exact Nat.mul_le_mul_left _ (log_size ht).le
  have he1 : 16 * (2*ell n*(c*(j+tee n))) ≤ j*(C*ell n) := by
    calc
      _ ≤ 16 * (2*ell n*(c*(j+j))) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = j*(64*c*ell n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
  have he2 : 16 * ((2*tee n+2)*(3*(C*ell n))) ≤ j*(C*ell n) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine hglob.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hN _)
      (Nat.pow_le_pow_left hM _)).trans ?_)
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- An unconditional probability estimate once the two finite counts and
the structural containers are available. -/
theorem wide_transfer {n a c u C : ℕ} (loc : LocalEstimate)
    (glob : ∀ j, 128*tee n < j →
      (batch (univ : Finset (Sym n)) (C*ell n) j).card ≤
        n.factorial ^ (c*(j+tee n)) * (2*(C*ell n))^(3*(C*ell n)))
    (hQ : ∀ j, 1 ≤ j → j ≤ 128*tee n → Covers n a (C * ell n) j)
    (hw : Work n) (ht : 4 ≤ tee n) (hL : 6*C + 1 ≤ ell n) (hCT : u*C ≤ tee n)
    (hu : 1 ≤ u) (hC : 32*(a*u+1) ≤ C) (hC' : 64*c ≤ C)
    (hsmall : 96*u*C ≤ 2^(C/16)) (hmid : ∀ j ≥ u, 96*j ≤ 2^(j/16)) :
    (bad (Sym n) (C*ell n)).card * 2^(C*ell n/8) ≤ 4*(C*ell n+3)*total (Sym n) := by
  have hcp : 1 ≤ C := by omega
  have hUT : u ≤ tee n := (Nat.le_mul_of_pos_right _ hcp).trans hCT
  have hct : C ≤ tee n := (Nat.le_mul_of_pos_left _ hu).trans hCT
  have hca : 32*(a+1) ≤ C := by have := Nat.le_mul_of_pos_right a hu; omega
  have hb := Nat.le_mul_of_pos_left (ell n) hcp
  refine finite_reduction _ _ _ (by omega) hu hb ?_
    (small_estimate loc (hQ u hu (by omega)) hw hu hCT hC hsmall) ?_
  · calc
      _ = (6*C+1)*ell n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hL
  · intro j hj
    have hpos := hu.trans hj
    by_cases h : j ≤ 128*tee n
    · exact medium_estimate loc (hQ j hpos h) hw hpos h hct hca (hmid j hj)
    · exact large_estimate (glob _ (by omega)) hct ht (by omega) hC' (by omega)

/-- The precise integer form of the exponential tail. -/
def ExponentialTail : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (bad (Sym n) (C*ell n)).card * 2^(C*ell n/8) ≤ 4*(C*ell n+3)*total (Sym n)

/-- Quantitative convergence built from the two elementary counts. The proof
does not use `LocalCFPY` or `ProperCFPY`. -/
theorem exponential (loc : LocalEstimate) (glob : GlobalEstimate)
    (layers : Supply 128) : ExponentialTail := by
  obtain ⟨c,hglob⟩ := glob
  obtain ⟨a,C₁,hcover⟩ := layers
  obtain ⟨u₀,hmid⟩ := exp_base 96
  let u := u₀ + 1
  have hu : 1 ≤ u := by unfold u; omega
  obtain ⟨C₂,hsmall⟩ := exp_base (96*u)
  obtain ⟨W,hW⟩ := work_eventually
  let C₀ := C₁ + C₂ + 32*(a*u+1) + 64*c + 1
  refine ⟨C₀, by unfold C₀; omega, ?_⟩
  intro C hC
  have hC₁ : C₁ ≤ C := by unfold C₀ at hC; omega
  have hC₂ : C₂ ≤ C := by unfold C₀ at hC; omega
  have hca : 32*(a*u+1) ≤ C := by unfold C₀ at hC; omega
  have hcc : 64*c ≤ C := by unfold C₀ at hC; omega
  have hcp : 1 ≤ C := by omega
  obtain ⟨n₁,hQ⟩ := hcover C hC₁
  let T := u*C + (6*C+1) + 64
  refine ⟨n₁ + W + 2^T + 1, ?_⟩
  intro n hn
  have hL := n_le_ell_succ n
  have ht : T ≤ tee n :=
    Nat.le_log_of_pow_le (by decide) (show 2^T ≤ ell n by omega)
  have hTL : T ≤ ell n := ht.trans (Nat.log_le_self _ _)
  have hsize : 6*C+1 ≤ ell n := by unfold T at hTL; omega
  have hCT : u*C ≤ tee n := by unfold T at ht; omega
  have hct : C ≤ tee n := (Nat.le_mul_of_pos_left _ hu).trans hCT
  have ht4 : 4 ≤ tee n := by unfold T at ht; omega
  have hlarge : 64 ≤ C*ell n := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hcp)
    unfold T at hTL
    omega
  have hnw : n₁ + W ≤ n := (Nat.le_add_right (n₁+W) (2^T)).trans ((Nat.le_succ _).trans hn)
  have hQ' : ∀ j, 1 ≤ j → j ≤ 128*tee n → Covers n a (C*ell n) j := by
    intro j hj htj
    obtain ⟨hm,⟨L⟩⟩ := hQ n (by omega) j hj htj
    exact L.containers hm hj
  exact wide_transfer loc (hglob n C · hlarge hcp hct)
    hQ' (hW n (by omega)) ht4 hsize hCT hu hca hcc (hsmall C hC₂)
    (fun j hj => hmid j (by unfold u at hj; omega))

theorem ExponentialTail.high_probability (h : ExponentialTail) : HighProbability := by
  obtain ⟨C₀,h₀,h⟩ := h
  refine ⟨C₀,h₀,fun C hC k => ?_⟩
  obtain ⟨M,hM⟩ := exp_base 8
  obtain ⟨N,hN⟩ := h C hC
  refine ⟨N+64+16*k+M+1, fun n hn => ?_⟩
  have hf := hN n (by omega)
  have hlarge : 64 + 16*k + M ≤ C*ell n := by
    have := n_le_ell_succ n
    exact le_trans (by omega : 64 + 16*k + M ≤ ell n) (Nat.le_mul_of_pos_left _ (h₀.trans hC))
  let m := C * ell n
  have htail : 2^k * (4*(m+3)) ≤ 2^(m/8) := by
    change 64 + 16*k + M ≤ m at hlarge
    have h := (show 4*(m+3) ≤ 8*m by omega).trans (hM m (by omega))
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*(m+3) by omega)
  calc
    _ = (bad (Sym n) m).card * (2^k * (4*(m+3))) := by unfold m; ring
    _ ≤ (bad (Sym n) m).card * 2^(m/8) := Nat.mul_le_mul_left _ htail
    _ ≤ 4*(m+3)*total (Sym n) := hf
    _ = _ := Nat.mul_comm _ _

theorem probability (loc : LocalEstimate) (glob : GlobalEstimate)
    (layers : Supply 128) : HighProbability :=
  (exponential loc glob layers).high_probability

end Ramsey.Scales
