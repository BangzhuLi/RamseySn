module

public import Ramsey.ScalesCounts

@[expose] public section

/-!
# The nonidentity inversion-orbit experiment

A sample is one free Boolean colour for each nonidentity orbit of inversion.
The intermediate transfer also sampled one irrelevant bit at the identity.
We construct a bijection and prove both the full count and the failure
count of the larger experiment are exactly twice the corresponding
nonidentity counts. The final probability bound uses only integer counts.
-/

namespace Ramsey.Precise

open Finset Ramsey.Transfer Ramsey.Scales
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Nonidentity elements of the group. -/
abbrev Nonidentity (G : Type) [Group G] := {g : G // g ≠ 1}

/-- The orbit of the identity has been deleted. -/
abbrev Orbit (G : Type) [Group G] [Fintype G] [DecidableEq G] :=
  {i : Coin G // i ≠ tag (1 : G)}

section Group
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- A nonidentity element belongs to exactly the orbit used as its label. -/
def orbit (g : Nonidentity G) : Orbit G :=
  ⟨tag g.val, by
    intro e
    have h := (tag_eq_iff g.val 1).mp e
    exact g.property (by simpa only [inv_one, or_self] using h)⟩

theorem orbit_eq (g h : Nonidentity G) :
    orbit g = orbit h ↔ g.val = h.val ∨ g.val = h.val⁻¹ := by
  rw [← tag_eq_iff]
  exact Subtype.ext_iff

theorem orbit_surjective : Function.Surjective (orbit (G := G)) := by
  rintro ⟨⟨i, hi⟩, hne⟩
  obtain ⟨g, _, rfl⟩ := mem_image.mp hi
  have hg : g ≠ 1 := by
    intro e
    subst g
    exact hne rfl
  exact ⟨⟨g,hg⟩,rfl⟩

omit [Fintype G] [DecidableEq G] in
def inverse (g : Nonidentity G) : Nonidentity G :=
  ⟨g.val⁻¹, inv_ne_one.mpr g.property⟩

/-- The induced colouring has exactly the domain in the question. -/
def colour (c : Orbit G → Bool) (g : Nonidentity G) : Bool := c (orbit g)

theorem symmetric (c : Orbit G → Bool) (g : Nonidentity G) :
    colour c g = colour c (inverse g) := by
  unfold colour
  exact congrArg c (Subtype.ext (tag_inv g.val).symm)

omit [Fintype G] [DecidableEq G] in
def difference (x y : G) (h : x ≠ y) : Nonidentity G :=
  ⟨x⁻¹*y, fun he => h (inv_mul_eq_one.mp he)⟩

omit [Fintype G] [DecidableEq G] in
def Monochromatic (f : Nonidentity G → Bool) (A : Finset G) : Prop :=
  ∃ b : Bool, ∀ x ∈ A, ∀ y ∈ A, ∀ h : x ≠ y, f (difference x y h) = b

/-- Independent fair bits are counted uniformly, with one bit for each
nonidentity orbit. -/
def failures (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    Finset (Orbit G → Bool) :=
  univ.filter (fun c => ∃ A : Finset G, m ≤ A.card ∧ Monochromatic (colour c) A)

theorem failure_iff {m : ℕ} {c : Orbit G → Bool} :
    c ∈ failures G m ↔ ∃ A : Finset G, m ≤ A.card ∧ Monochromatic (colour c) A := by
  simp only [failures, mem_filter, mem_univ, true_and]

/-- Split off the identity bit. -/
def splitBit : (Coin G → Bool) ≃ Bool × (Orbit G → Bool) where
  toFun c := (c (tag 1), fun i => c i.val)
  invFun a i := if h : i = tag 1 then a.1 else a.2 ⟨i,h⟩
  left_inv c := by
    funext i
    dsimp only
    split
    · next h => exact congrArg c h.symm
    · rfl
  right_inv a := by
    apply Prod.ext
    · simp
    · funext i
      simp [i.property]

theorem forget_bit {m : ℕ} {c : Coin G → Bool} :
    c ∈ bad G m ↔ (splitBit c).2 ∈ failures G m := by
  rw [bad_iff, failure_iff]
  rfl

/-- A uniform pairing of the failing colourings, including the edge cases
m=0 or m=1. -/
def splitBad (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    ↥(bad G m) ≃ Bool × ↥(failures G m) where
  toFun c := ((splitBit c.val).1, ⟨(splitBit c.val).2,forget_bit.mp c.property⟩)
  invFun p := ⟨splitBit.symm (p.1,p.2.val), by
    rw [forget_bit, Equiv.apply_symm_apply]
    exact p.2.property⟩
  left_inv c := Subtype.ext (splitBit.symm_apply_apply c.val)
  right_inv p := by
    have h := splitBit.apply_symm_apply (p.1,p.2.val)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (Subtype.ext h₂)

theorem double_bad (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    (bad G m).card = 2 * (failures G m).card := by
  have h := Fintype.card_congr (splitBad G m)
  rwa [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at h

theorem double_total (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    total G = 2 * 2^Fintype.card (Orbit G) := by
  rw [total_eq, Fintype.card_congr (splitBit (G := G)), Fintype.card_prod,
    Fintype.card_bool, card_bool_colorings]

/-- Equality of failure probabilities in cross-multiplied form. -/
theorem exact_ratio (G : Type) [Group G] [Fintype G] [DecidableEq G] (m : ℕ) :
    (bad G m).card * 2^Fintype.card (Orbit G) = (failures G m).card * total G := by
  rw [double_bad, double_total]
  ring

theorem orbit_estimate {m : ℕ}
    (h : (bad G m).card * 2^(m/8) ≤ 4*(m+3)*total G) :
    (failures G m).card * 2^(m/8) ≤ 4*(m+3)*2^Fintype.card (Orbit G) := by
  rw [double_bad, double_total] at h
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc 2, ← mul_assoc 2, mul_comm 2 (4*(m+3)), mul_assoc (4*(m+3))]
  exact h

end Group

/-- For every sufficiently large fixed C, the proportion of colourings
containing a monochromatic set of size at least m is at most
4(m+3) times 2 to the power minus floor(m/8), eventually in n.
Here m is C times floor(log₂(n!)). -/
def RandomBound : Prop :=
  ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    let m := C * Nat.log 2 n.factorial
    (failures (Sym n) m).card * 2^(m/8) ≤
      4*(m+3)*2^Fintype.card (Orbit (Sym n))

/-- The deterministic problem with an explicit nonidentity domain. -/
def NonidentityGraphBound : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ f : Nonidentity (Sym n) → Bool, (∀ g, f g = f (inverse g)) ∧
      ∀ A : Finset (Sym n), Monochromatic f A → A.card ≤ C * Nat.log 2 n.factorial

theorem statement (h : Ramsey.Scales.ExponentialTail) : RandomBound ∧ GraphBound := by
  refine ⟨?_, graph_of_tail h.high_probability⟩
  obtain ⟨C₀,h₀,h⟩ := h
  refine ⟨C₀,h₀,fun C hC => ?_⟩
  obtain ⟨N,hN⟩ := h C hC
  exact ⟨N,fun n hn => orbit_estimate (hN n hn)⟩

theorem restrict_graph (h : GraphBound) : NonidentityGraphBound := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨c,hs,hb⟩ := h n hn
  exact ⟨fun g => c g.val, fun g => (hs g.val).symm, fun A hA => hb A hA⟩

theorem faithful (h : Ramsey.Scales.ExponentialTail) :
    RandomBound ∧ NonidentityGraphBound :=
  ⟨(statement h).1,restrict_graph (statement h).2⟩

end
end Ramsey.Precise
