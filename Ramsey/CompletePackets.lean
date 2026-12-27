module

public import Ramsey.Joint
public import Ramsey.High
public import Ramsey.Low

@[expose] public section

/-!
# Complete packet construction

Both halves use the same fixed public record. All choices of sample and
headers have been accounted for before any graph colouring is chosen.
-/
namespace Ramsey.Fixed
open Finset Ramsey.Transfer Ramsey.Budget Ramsey.Scales Ramsey.Common Ramsey.Reduction
open scoped Classical
noncomputable section

variable {n m j B u count : ℕ} {p : Parameters} {T : Tables n p}
  {a : Fin count → Fin p.s → Sym n}

def assemble (cfg : Good p n m j B u) (D : Finset (Sym n))
    (hd : p.s * D.card ≤ n^5) (ha : Function.Injective a)
    (ins : ∀ x, Input n m u p T (a x)) : Assembly.Packet n m j (ell n) := by
  let H := Ramsey.High.build cfg ins
  let L := Ramsey.LowSide.build cfg ins
  refine {
    p := p
    slack := cfg.slack
    width_pos := by rw [cfg.width]; exact lt_of_lt_of_le (by decide : 0 < 16) cfg.tlarge
    capacity := by rw [cfg.width]; exact cfg.size.le
    dict := D
    small := hd
    count := count
    centre := a
    unique := ha
    A := fun x => (ins x).A
    size := fun x => (ins x).card
    block := T.block
    cutoff := u
    balance := fun x => (ins x).bal
    msg := Sum.elim H.msg L.msg
    sets := ?_
    headers := ?_
    highBound := H.highBound
    fresh := L.fresh
    lowBound := L.lowBound
    lowSplit := L.lowSplit }
  · intro x i
    cases i with
    | inl t => exact H.sets x t
    | inr t => exact L.sets x t
  · intro x
    have hh := H.headers x
    have hl := L.headers x
    unfold Assembly.Index Frequencies.Message
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun i =>
      ((Sum.elim H.msg L.msg i).selected x).card), Fintype.card_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, add_mul]
    omega

theorem can_assemble (cfg : Good p n m j B u) : CanAssemble cfg := by
  intro D hd count T a ha ins
  exact ⟨assemble cfg D hd ha ins, rfl, le_rfl,
    fun x => ⟨x, fun i => ⟨i,rfl⟩⟩⟩

/-- No structural input is needed for this joint coding theorem. -/
theorem joint_packets {n m j s r : ℕ} (ready : Ready n m j s r)
    (D : Finset (Sym n)) (hd : D.card ≤ (n^2)^2) : JointPackets n m j s D :=
  joint_of_assembly ready (can_assemble (ready_good ready)) D hd

end
end Ramsey.Fixed
