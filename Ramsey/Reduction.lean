module

public import Ramsey.Kernels
public import Ramsey.Assembly

@[expose] public section

/-!
# A conditional reduction with separate structural and coding inputs

The stream premise speaks only about finite records for tuples in a fixed
dictionary. It assumes neither a bound on the number of tuples nor a
probability bound. We obtain the count by the adaptive projection theorem.
-/

namespace Ramsey.Reduction

open Finset Ramsey.Transfer Ramsey.Kernels Ramsey.Words Ramsey.Transport
open scoped Classical

/-- For a fixed dictionary, every eligible partition has a tuple of
representatives in one public class. Only the class count and the sum
of local bit lengths are budgeted. -/
def JointStreams (n m j s H B : ℕ) (D : Finset (Sym n)) : Prop :=
  ∃ (z : ℕ) (P : Fin z → StreamProfile n m B), z ≤ 2 ^ H ∧
    (∀ w, (P w).dict = D ∧ (P w).rows ≤ s) ∧
    ∀ A ∈ batch (univ : Finset (Sym n)) m j, ∀ rep : ↥A → ↥A,
      (∀ a, rep (rep a) = rep a) → (univ.image rep).card ≤ s →
      (∀ a, a.val * (rep a).val⁻¹ ∈ D) →
      ∃ w, ∃ x : Fin (P w).count,
        ∀ a, ∃ i, (P w).centre x i = (rep a).val

theorem conditional_layer {n m j a B H s : ℕ} (hm : 0 < m)
    (pool : Finset (Finset (Sym n)))
    (hcost : pool.card * 2 ^ (H+B) ≤ 2 ^ (a*j*ell n))
    (partitions : ∀ A ∈ batch (univ : Finset (Sym n)) m j,
      ∃ D ∈ pool, ∃ rep : ↥A → ↥A,
        (∀ y, rep (rep y) = rep y) ∧ (univ.image rep).card ≤ s ∧
        ∀ y, y.val * (rep y).val⁻¹ ∈ D)
    (streams : ∀ D ∈ pool, JointStreams n m j s H B D) :
    Covers n a m j := by
  classical
  have h : ∀ D : ↥pool, JointStreams n m j s H B D.val := fun D => streams _ D.property
  unfold JointStreams at h
  choose z P hz hp hrep using h
  let family (D : ↥pool) := univ.biUnion fun w => (P D w).toProfile.family
  have localBound (D : ↥pool) : (family D).card ≤ 2 ^ (H+B) := by
    calc
      _ ≤ ∑ w, (P D w).toProfile.family.card := card_biUnion_le
      _ ≤ ∑ _ : Fin (z D), 2 ^ B :=
        sum_le_sum fun w _ => (P D w).toProfile.family_size hm
      _ = z D * 2 ^ B := by simp
      _ ≤ 2 ^ H * 2 ^ B := Nat.mul_le_mul_right _ (hz D)
      _ = 2 ^ (H+B) := (pow_add _ _ _).symm
  refine ⟨univ.biUnion family, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ D, (family D).card := card_biUnion_le
      _ ≤ ∑ _D : ↥pool, 2 ^ (H+B) := sum_le_sum fun D _ => localBound D
      _ = pool.card * 2 ^ (H+B) := by simp
      _ ≤ _ := hcost
  · intro Y hY
    obtain ⟨D, _, hd⟩ := mem_biUnion.mp hY
    obtain ⟨w, _, hw⟩ := mem_biUnion.mp hd
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw
    exact (P D w).toProfile.box_small x
  · intro A hA
    obtain ⟨D, hd, rep, hr, hs, he⟩ := partitions A hA
    let e : ↥pool := ⟨D, hd⟩
    obtain ⟨w, x, hx⟩ := hrep e A hA rep hr hs he
    refine ⟨(P e w).toProfile.box x, mem_biUnion.mpr ⟨e, mem_univ _, ?_⟩, ?_⟩
    · exact mem_biUnion.mpr ⟨w, mem_univ _, mem_image_of_mem _ (mem_univ x)⟩
    · intro g hg
      let t : ↥A := ⟨g, hg⟩
      obtain ⟨i, hi⟩ := hx t
      refine ((P e w).toProfile.mem_box x g).mpr ⟨i, g * (rep t).val⁻¹, ?_, ?_⟩
      · change g * (rep t).val⁻¹ ∈ (P e w).dict
        rw [(hp e w).1]
        exact he t
      · change g * (rep t).val⁻¹ * (P e w).centre x i = g
        rw [hi, mul_assoc, inv_mul_cancel, mul_one]

/-- A packet has actual threshold sets and individual header and literal
charges. The aggregate code bound follows from them. -/
def JointPackets (n m j s : ℕ) (D : Finset (Sym n)) : Prop :=
  ∃ (z : ℕ) (P : Fin z → Ramsey.Assembly.Packet n m j (ell n)), z ≤ 2 ^ ell n ∧
    (∀ w, (P w).dict = D ∧ (P w).p.s ≤ s) ∧
    ∀ A ∈ batch (univ : Finset (Sym n)) m j, ∀ rep : ↥A → ↥A,
      (∀ a, rep (rep a) = rep a) → (univ.image rep).card ≤ s →
      (∀ a, a.val * (rep a).val⁻¹ ∈ D) →
      ∃ w, ∃ x : Fin (P w).count,
        ∀ a, ∃ i, (P w).centre x i = (rep a).val

theorem streams_of_packets {n m j s : ℕ} {D : Finset (Sym n)}
    (h : JointPackets n m j s D) :
    JointStreams n m j s (ell n) (1516344 * j * ell n) D := by
  obtain ⟨z, P, hz, hp, ht⟩ := h
  exact ⟨z, fun w => (P w).toStream, hz, hp, ht⟩

/-- All parameters for one layer, without any assumption about the
resulting number of containers, target sets, or colourings. -/
structure Layer (n m j a : ℕ) where
  rank : ℕ
  mult : ℕ
  size : ℕ
  indexBase : ℕ
  numTypes : ℕ
  model : Fin numTypes → Type
  [group : ∀ i, Group (model i)]
  [finite : ∀ i, Fintype (model i)]
  types : ∀ F : Subgroup (Sym n), Nat.card F ≤ size →
    ∃ i, Nonempty (model i ≃* F)
  index : ∀ i, IndexBound (model i) indexBase
  sizes : ∀ i, Fintype.card (model i) ≤ size
  structureInput : StructureInput (Sym n) (129*j^10) rank mult
  sizeOK : 256*j^15*m ≤ size
  cost : ((rank+1) * (numTypes * (n*size*indexBase)^n *
      (n.factorial * (size+1))^rank)) * 2^(ell n + 1516344*j*ell n) ≤ 2^(a*j*ell n)
  packets : ∀ D : Finset (Sym n), D.card ≤ size^2 →
    JointPackets n m j (4*j^3*mult) D

theorem Layer.containers {n m j a : ℕ} (h : Layer n m j a)
    (hm : 0 < m) (hj : 0 < j) : Covers n a m j := by
  let _ := h.group
  let _ := h.finite
  obtain ⟨pool, hp, hd, hpart⟩ := public_errors n j h.rank h.mult
    h.model h.types h.index h.sizes h.structureInput hj
  rw [Fintype.card_fin] at hp
  refine conditional_layer hm pool ((Nat.mul_le_mul_right _ hp).trans h.cost)
    ?_ (fun D hD => streams_of_packets (h.packets D (hd D hD)))
  intro A hA
  obtain ⟨_, he, hsmall⟩ := mem_batch.mp hA
  apply hpart A
  · exact he.symm ▸ hm
  · change (diff A).card ≤ j * A.card
    rw [he]
    exact hsmall
  · rw [he]
    exact h.sizeOK

/-- Order of quantifiers for the remaining structural and coding work. -/
def LayerSupply : Prop :=
  ∃ a C₀ : ℕ, ∀ C ≥ C₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j : ℕ,
    1 ≤ j → j ≤ tee n → 0 < C * ell n ∧ Nonempty (Layer n (C * ell n) j a)

theorem containers (h : LayerSupply) : ∃ a, LinearContainers a := by
  obtain ⟨a, c, h⟩ := h
  refine ⟨a, c, fun C hC => ?_⟩
  obtain ⟨n₀, hn⟩ := h C hC
  refine ⟨n₀, fun n he j hj ht => ?_⟩
  obtain ⟨hm, ⟨layer⟩⟩ := hn n he j hj ht
  exact layer.containers hm hj

/-- Main conditional theorem. Both mathematical inputs remain visible. -/
theorem main (count : ∃ c, ProperCFPY c) (supply : LayerSupply) :
    HighProbability ∧ GraphBound :=
  ⟨high_probability_of_proper_count count (containers supply),
   graph_of_proper_count count (containers supply)⟩

end Ramsey.Reduction
