module
public import EffectiveBGT.QuasipolyBox

/-! The terminal size bound also applies to the entire original
72-fold window. This pays for the global coset count directly. -/

@[expose] public noncomputable section
namespace BGT.Root
open Finset Local Local.Chart

set_option exponentiation.threshold 30000000

variable {u E t : ℕ}

theorem final_cost (tp : 0 < t) (et : E ≤ 2*t) :
    2*(2*E) ≤ 10000*t ∧ E*(halvings (2*E)+1) ≤ 10000*(t*t) := by
  constructor
  · omega
  have p := Nat.mul_le_mul et (show halvings (2*E)+1 ≤ 811*t by unfold halvings; omega)
  nlinarith only [p,sq_nonneg t]

theorem quasi_cost (h : Size u) :
    let E := u^3502+(u^7006)^1650
    2*(2*E) ≤ u^11560000 ∧ E*(halvings (2*E)+1) ≤ u^23120000 := by
  rw [← pow_mul,show 7006*1650=11559900 by decide]
  have z := h.pow (by decide : 3502 ≤ 11559900)
  obtain ⟨a,b⟩ := final_cost (pow_pos h.pos 11559900)
    (show u^3502+u^11559900 ≤ 2*u^11559900 by omega)
  rw [← pow_add] at b
  exact ⟨a.trans (h.grow_nat (by decide)),b.trans (h.grow_nat (by decide))⟩

theorem quasi_scale (k : ℕ) :
    let u := max (2^32) (Nat.clog 2 k)
    2^32 ≤ u ∧ k ≤ 2^u :=
  ⟨le_max_left _ _,(Nat.le_pow_clog (by decide : 1 < 2) k).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))⟩

theorem window_box {G : Type} {L : Local G} {K : Local.Budget} {A : Finset G}
    (h : L.Covered K A) (lo : 2^32 ≤ u) (lim : param K ≤ 2^u) :
    ∃ (P : Finset G) (r : ℕ) (c : ℝ), P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      (∀ W : Finset G, (W : Set G) ⊆ L.power A 72 → W.card ≤ 2^(u^23120000)*P.card) ∧
      (∃ X ⊆ A, X.card ≤ 2^(u^23120000) ∧ (A : Set G) ⊆ L.pair X P) ∧
      r ≤ u^11560000 ∧ c ≤ 2^(u^11560000) ∧ Wide L P r c := by
  classical
  let : Fintype (Window L A) := (finite_window h).fintype
  have C := scales lo
  obtain ⟨Z⟩ := C.rich h lim
  obtain ⟨P,r,ne,sub,sz,⟨X,xs,xc,cover⟩,hr,wide⟩ := Z.box
  obtain ⟨a,b⟩ := quasi_cost C.first
  refine ⟨P,r,_,ne,sub,?_,⟨X,xs,xc.trans (Nat.pow_le_pow_right (by decide) b),cover⟩,
    hr.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans a),
    ?_,wide⟩
  · intro W hw
    exact (window_lower hw).trans (sz.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) b)))
  rw [normalC_eq]
  exact two_pow_mono a

end BGT.Root
