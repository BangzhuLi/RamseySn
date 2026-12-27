module

public import Ramsey.Intermediate

@[expose] public section

/-!
# A smaller range of kernel orders

The kernel of the word box has order at most n times a fixed power
of log n in the range needed in the random graph problem. Enumeration
of groups of every order is therefore unnecessary.
-/

namespace Ramsey.Tight
open Ramsey.Scales Ramsey.Transfer Ramsey.Reduction Ramsey.Kernels Finset
open scoped Classical
noncomputable section

def cap (n : ℕ) := n * tau n ^ 30

/-- One representative of each isomorphism type that can actually occur. -/
def Pool : Prop := ∃ N : ℕ, ∀ n ≥ N, ∃ P : Finset (Subgroup (Sym n)),
  P.card ≤ 2^(256 * ell n) ∧ (∀ H ∈ P, Nat.card H ≤ cap n) ∧
    ∀ H : Subgroup (Sym n), Nat.card H ≤ cap n → ∃ K ∈ P, Nonempty (K ≃* H)

theorem cap_upper {n : ℕ} (h : 1 * tau n ^ 30 ≤ n) : cap n ≤ n^2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_left n (by omega)

theorem cap_lower (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j ≤ 128 * tee n, 256 * j ^ 15 * (C * ell n) ≤ cap n := by
  let K := 256 * 256^15 * C
  refine ⟨2^K, fun n hn j hj => ?_⟩
  have hx : K ≤ tau n := (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans
    (Nat.le_add_right _ _)
  have ht : 0 < tau n := by unfold tau; omega
  calc
    _ ≤ 256 * (256*tau n)^15 * (C * (n*tau n)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hj.trans
        ((Nat.mul_le_mul_left _ (tee_upper n)).trans_eq (by ring))) _))
        (Nat.mul_le_mul_left _ (ell_upper n))
    _ = n * (K * (tau n)^16) := by unfold K; ring
    _ ≤ n * (tau n * (tau n)^16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right ht (by decide))

theorem cap_cost {R j n rank numTypes : ℕ}
    (hn : 16 ≤ n) (hle : n ≤ ell n) (hj : 1 ≤ j) (hc : cap n ≤ n^2)
    (hr : rank ≤ R*j) (ht : numTypes ≤ 2^(256*ell n)) :
    ((rank+1) * (numTypes * (n*cap n*cap n)^n *
      (n.factorial * (cap n+1))^rank)) * 2^(ell n + 1516344*j*ell n) ≤
    2^((256 + exponent R) * j * ell n) := by
  have h0 := dictionary_cost hn hle hj hr (Nat.one_le_pow (ell n) 2 (by decide))
  have h1 := Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul_left n hc) hc) n
  have h2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left n.factorial (Nat.succ_le_succ hc)) rank
  have h3 : numTypes ≤ 2^(256 * j * ell n) := ht.trans
    (Nat.pow_le_pow_right (by decide) (by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hj)))
  rw [Nat.add_mul 256 (exponent R), Nat.add_mul (256*j) (exponent R*j), pow_add (2:ℕ) (256*j*ell n)]
  refine le_trans ?_ (Nat.mul_le_mul h3 h0)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (rank+1)
    (Nat.mul_le_mul (Nat.mul_le_mul_left numTypes h1) h2)))
  exact le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)

theorem supply {a b : ℕ} (g : BoxInput a b) (models : Pool) : Supply 128 := by
  let c : ℕ := (2^32)^(a+b)
  obtain ⟨N, hN⟩ := models
  obtain ⟨R, hR⟩ := polylog_linear c (a+b)
  obtain ⟨T, hT⟩ := polylog (K := 1) (D := 30)
  obtain ⟨Q, hQ⟩ := bandLog_quartic c (a+b)
  refine ⟨256 + exponent R, 1, fun C hC => ?_⟩
  obtain ⟨M, hM⟩ := cap_lower C
  refine ⟨N+T+Q+M+C+2^256+16, fun n hn j hj hjt => ?_⟩
  have hn16 : 16 ≤ n := by omega
  have hτ : 256 ≤ tau n := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^256 ≤ n)
    unfold tau
    omega
  have hnℓ : n ≤ ell n := by
    have := ell_lower hn16
    have := Nat.mul_le_mul_left n (by omega : 8 ≤ tau n)
    omega
  obtain ⟨P, hp, hsize, htypes⟩ := hN n (by omega)
  let e := (Fintype.equivFin ↥P).symm
  let rank := guptaU (129*j^10)^a
  let mult := 2^(guptaU (129*j^10)^b)
  have hr : rank ≤ R*j := (gupta_power (Nat.le_add_right a b)).trans (hR j hj)
  have hml : mult ≤ 2^(c * tau j^(a+b)) :=
    Nat.pow_le_pow_right (by decide) (gupta_power (Nat.le_add_left b a))
  have hx := ready hC (by omega : C ≤ n) hn16 hτ (hQ n (by omega))
    hj hjt (Nat.pow_pos (by decide)) hml
  have hcap := cap_upper (hT n (by omega))
  have hs (i) : Fintype.card (e i).val ≤ cap n := by
    rw [← Nat.card_eq_fintype_card]
    exact hsize _ (e i).property
  refine ⟨Nat.mul_pos hC (by omega), ⟨{
    rank := rank
    mult := mult
    size := cap n
    indexBase := cap n
    numTypes := Fintype.card ↥P
    model := fun i => ↥(e i).val
    group := fun _ => inferInstance
    finite := fun _ => inferInstance
    sizes := hs
    index := fun i => index_bound_of_card_le (hs i)
    types := ?_
    structureInput := g n _ (Nat.mul_pos (by decide) (Nat.pow_pos hj))
    sizeOK := hM n (by omega) j hjt
    cost := cap_cost hn16 hnℓ hj hcap hr (by rw [Fintype.card_coe]; exact hp)
    packets := fun D hd => Fixed.joint_packets hx D (hd.trans (Nat.pow_le_pow_left hcap _))
  }⟩⟩
  intro F hF
  obtain ⟨K,hK,he⟩ := htypes F hF
  refine ⟨e.symm ⟨K,hK⟩, ?_⟩
  have aux (x : ↥P) (h : x = ⟨K,hK⟩) : Nonempty (x.val ≃* F) := by
    subst x
    exact he
  exact aux _ (e.apply_symm_apply _)

end
end Ramsey.Tight
