module

public import Ramsey.PublicCost
public import Ramsey.CommonSample

@[expose] public section

/-! A single family of packets, indexed by the common public information.
No label, centre or witness is paid for as a separate public permutation. -/

namespace Ramsey.Fixed
open Finset Ramsey.Transfer Ramsey.Budget Ramsey.Scales Ramsey.Common Ramsey.Reduction
open scoped Classical
noncomputable section
variable {n m j s r B u : ℕ} {p : Parameters}

/-- Channel assembly is independent of where the shared sample came from. -/
def CanAssemble (_cfg : Good p n m j B u) : Prop :=
  ∀ (D : Finset (Sym n)), p.s * D.card ≤ n^5 →
  ∀ {count : ℕ} {T : Tables n p} {a : Fin count → Fin p.s → Sym n},
    Function.Injective a → (∀ x, Input n m u p T (a x)) →
    ∃ P : Assembly.Packet n m j (ell n), P.dict = D ∧ P.p.s ≤ p.s ∧
      ∀ x : Fin count, ∃ t : Fin P.count, ∀ i : Fin p.s, ∃ l, P.centre t l = a x i

theorem packet_for_table (cfg : Good p n m j B u) (assemble : CanAssemble cfg)
    (D : Finset (Sym n)) (hd : p.s * D.card ≤ n^5) (T : Tables n p) :
    ∃ P : Assembly.Packet n m j (ell n), P.dict = D ∧ P.p.s ≤ p.s ∧
      ∀ a : Fin p.s → Sym n, Input n m u p T a →
        ∃ t : Fin P.count, ∀ i, ∃ l, P.centre t l = a i := by
  let Ω := {a : Fin p.s → Sym n // Nonempty (Input n m u p T a)}
  let e := (Fintype.equivFin Ω).symm
  let v := fun i => (e i).val
  have hu : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨P, hp, hs, hall⟩ := assemble D hd hu (fun i => (e i).property.some)
  refine ⟨P, hp, hs, fun a ha => ?_⟩
  have ht := hall (e.symm ⟨a,⟨ha⟩⟩)
  unfold v at ht
  rw [e.apply_symm_apply] at ht
  exact ht

theorem choose_labels (ready : Ready n m j s r)
    (D : Finset (Sym n)) (A : Finset (Sym n))
    (hA : A ∈ batch (univ : Finset (Sym n)) m j) (rep : ↥A → ↥A)
    (hs : (univ.image rep).card ≤ s) (he : ∀ y, y.val * (rep y).val⁻¹ ∈ D) :
    ∃ (b : Book (parameters n m j s r) D) (a : Fin (parameters n m j s r).s → Sym n),
      Nonempty (Input n m (cutoff m r) (parameters n m j s r) (tables b) a) ∧
      ∀ x, ∃ i, a i = (rep x).val := by
  obtain ⟨_, hm, hd⟩ := mem_batch.mp hA
  have hpos : 0 < A.card := by have := ready.hn; have := ready.hm; omega
  obtain ⟨a, ha, piece, hp⟩ := enumerate A hpos rep hs
  have hoff (b) (hb : b ∈ A) : b * (a (piece b))⁻¹ ∈ D := by
    have hh : a (piece b) = (rep ⟨b,hb⟩).val := hp ⟨b,hb⟩
    rw [hh]
    exact he ⟨b,hb⟩
  obtain ⟨block, hbl⟩ := balanced ready A hm
  obtain ⟨g, hg⟩ := sample_exists (ready_good ready) A hm hd a ha piece block
  obtain ⟨b, hb⟩ := materialise A hm a piece hoff block hbl g hg
  exact ⟨b, a, hb, fun x => ⟨piece x.val, hp x⟩⟩

theorem joint_of_assembly (ready : Ready n m j s r)
    (assemble : CanAssemble (ready_good ready))
    (D : Finset (Sym n)) (hd : D.card ≤ (n^2)^2) : JointPackets n m j s D := by
  let p := parameters n m j s r
  have hs : s ≤ n := ready.hsB.trans
    ((Nat.le_self_pow (by decide : 100 ≠ 0) _).trans ready.hsmall)
  have hsmall : p.s * D.card ≤ n^5 := by
    calc
      _ ≤ n * (n^2)^2 := Nat.mul_le_mul hs hd
      _ = n^5 := by ring
  let e := (Fintype.equivFin (Book p D)).symm
  choose P hP hrow hrep using
    fun i => packet_for_table (ready_good ready) assemble D hsmall (tables (e i))
  refine ⟨_, P, public_bound ready D hd, fun w => ⟨hP w, hrow w⟩, ?_⟩
  intro A hA rep _ hs' he
  obtain ⟨b, a, ⟨inp⟩, hx⟩ := choose_labels ready D A hA rep hs' he
  have hi := hrep (e.symm b) a
  rw [e.apply_symm_apply] at hi
  obtain ⟨t, ht⟩ := hi inp
  refine ⟨e.symm b, t, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hx x
  obtain ⟨l, hl⟩ := ht i
  exact ⟨l, hl.trans hi⟩

end
end Ramsey.Fixed
