module

public import Ramsey.Transfer
public import Ramsey.Aggregation
public import Ramsey.Kraft

@[expose] public section

/-!
# From decodable local records to polynomial-size containers

A profile fixes the public information, including the dictionary and the
number of rows. It imposes no cardinality bound on the number of tuples.
The bound on tuples is a consequence of an adaptive code, even when the
selections change with the tuple. The profile need not be computable.
-/

namespace Ramsey.Profiles
open Finset Ramsey.Transfer
open scoped Classical

/-- Row inverse images at an output letter. Only the first n letters are read. -/
def column {n s : ℕ} (a : Fin s → Sym n) (i : ℕ) : Fin s → ℕ :=
  fun l => if h : i < n then ((a l).symm ⟨i, h⟩).val else 0

theorem columns_determine {n s : ℕ} {a b : Fin s → Sym n}
    (h : ∀ i < n, column a i = column b i) : a = b := by
  funext l
  have hs : (a l).symm = (b l).symm := by
    apply Equiv.ext
    intro y
    apply Fin.ext
    simpa only [column, dite_eq_left y.isLt] using congrFun (h y.val y.isLt) l
  exact congrArg (fun e : Sym n => e.symm) hs

/-- One public record. The local binary alphabets depend on the channel.
The cost constraint is per tuple, jointly across the channels. -/
structure Profile (n m B : ℕ) where
  rows : ℕ
  dict : Finset (Sym n)
  small : rows * dict.card ≤ n ^ 5
  count : ℕ
  centre : Fin count → Fin rows → Sym n
  unique : Function.Injective centre
  channels : ℕ
  alphabet : Fin channels → ℕ
  record : ∀ a, Fin count → Fin (alphabet a)
  select : ∀ a, Fin (alphabet a) → Finset ℕ
  code : ∀ a, Fin (alphabet a) → List Bool
  prefixFree : ∀ a u v, List.IsPrefix (code a u) (code a v) → u = v
  within : ∀ a x, select a (record a x) ⊆ range n
  covers : ∀ x i, i < n → m ≤ #{a | i ∈ select a (record a x)}
  recover : ∀ a x y, record a x = record a y →
    ∀ i ∈ select a (record a x), column (centre x) i = column (centre y) i
  budget : ∀ x, (∑ a, (code a (record a x)).length) ≤ B * m

namespace Profile
variable {n m B : ℕ} (P : Profile n m B)

/-- No uniform bound on the cost of an individual channel is needed. -/
theorem count_le (hm : 0 < m) : P.count ≤ 2 ^ B := by
  have h := Ramsey.Aggregation.adaptive_shearer (R := fun a => Fin (P.alphabet a))
    n m (B * m) (fun x => column (P.centre x)) P.record P.select
    (fun a r => (P.code a r).length)
    (fun _ _ e => P.unique (columns_determine e)) P.within P.covers P.recover
    (fun a => Ramsey.Kraft.inequality (P.code a) (P.prefixFree a)) P.budget
  rw [Fintype.card_fin, pow_mul] at h
  exact le_of_not_gt fun hc => (not_lt_of_ge h) (Nat.pow_lt_pow_left hc hm.ne')

/-- Union of right translates of the common dictionary. -/
def box (x : Fin P.count) : Finset (Sym n) :=
  univ.biUnion fun i => P.dict.image (fun d => d * P.centre x i)

theorem box_small (x : Fin P.count) : (P.box x).card ≤ n ^ 5 := by
  unfold box
  refine le_trans card_biUnion_le ?_
  refine le_trans (sum_le_sum (fun _ _ => card_image_le)) ?_
  simpa using P.small

theorem mem_box (x : Fin P.count) (g : Sym n) :
    g ∈ P.box x ↔ ∃ i, ∃ d ∈ P.dict, d * P.centre x i = g := by
  simp [box]

def family : Finset (Finset (Sym n)) := univ.image P.box

theorem family_size (hm : 0 < m) : P.family.card ≤ 2 ^ B :=
  le_trans card_image_le (by simpa using P.count_le hm)
end Profile

/-- A concrete encoding premise. One may use a different public record
and any valid tuple to witness each target. There is no probability input. -/
def Encodable (n m j H B : ℕ) : Prop :=
  ∃ (z : ℕ) (P : Fin z → Profile n m B), z ≤ 2 ^ H ∧
  ∀ A ∈ batch (univ : Finset (Sym n)) m j,
    ∃ w, ∃ x : Fin (P w).count, ∀ g ∈ A,
      ∃ i, ∃ d ∈ (P w).dict, d * (P w).centre x i = g

theorem containers_of_codes {n a m j H B : ℕ}
    (hm : 0 < m) (hcost : H + B ≤ a*j*ell n)
    (h : Encodable n m j H B) : Covers n a m j := by
  obtain ⟨z, P, hz, h⟩ := h
  refine ⟨univ.biUnion fun w => (P w).family, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ w, (P w).family.card := card_biUnion_le
      _ ≤ ∑ _w : Fin z, 2 ^ B := sum_le_sum fun w _ => (P w).family_size hm
      _ = z * 2 ^ B := by simp
      _ ≤ 2 ^ H * 2 ^ B := Nat.mul_le_mul_right _ hz
      _ = 2 ^ (H+B) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hcost
  · intro Y hY
    obtain ⟨w, _, hw⟩ := mem_biUnion.mp hY
    obtain ⟨x, _, rfl⟩ := mem_image.mp hw
    exact (P w).box_small x
  · intro A hA
    obtain ⟨w, x, hx⟩ := h A hA
    refine ⟨(P w).box x, mem_biUnion.mpr ⟨w, mem_univ _, ?_⟩, ?_⟩
    · exact mem_image_of_mem _ (mem_univ x)
    · exact fun g hg => ((P w).mem_box x g).mpr (hx g hg)

/-- The constant a is uniform in C. The starting degree may depend on C. -/
def CodeSupply (a : ℕ) : Prop :=
  ∃ C₀ : ℕ, ∀ C ≥ C₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j : ℕ, 1 ≤ j → j ≤ tee n →
    0 < C * ell n ∧ ∃ H B, H + B ≤ a*j*ell n ∧ Encodable n (C * ell n) j H B

theorem linear_containers {a : ℕ} (h : CodeSupply a) : LinearContainers a := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun C hC => ?_⟩
  obtain ⟨n₀, h₀⟩ := hc C hC
  refine ⟨n₀, fun n hn j hj ht => ?_⟩
  obtain ⟨hm, _, _, hbudget, hc⟩ := h₀ n hn j hj ht
  exact containers_of_codes hm hbudget hc

end Ramsey.Profiles
