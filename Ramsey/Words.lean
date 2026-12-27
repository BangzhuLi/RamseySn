module

public import Ramsey.Growth
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# Encoding a word box

Evaluate signed words in the ambient group. All that matters about the
budget on each index is that its allowed multiplicities form an initial
segment of the natural numbers. Thus the same argument applies to real
cutoffs. Prefix deletion works before passing to a quotient.

The kernel subgroup is recorded once. We count all possible boxes in terms
of the number of candidate kernels, even when the ranks vary.
-/

namespace Ramsey.Words

open Finset
open Ramsey.Growth

set_option autoImplicit false

variable {G : Type*} [Group G] {r : ℕ}

abbrev Word (r : ℕ) := List (Fin r × Bool)

def value (v : Fin r → G) (w : Word r) : G :=
  (w.map fun a => if a.2 then v a.1 else (v a.1)⁻¹).prod

def uses (i : Fin r) (w : Word r) : ℕ :=
  (w.filter (fun a => a.1 == i)).length

def fits (ok : Fin r → ℕ → Prop) (w : Word r) : Prop :=
  ∀ i, ok i (uses i w)

/-- The ambient word description needed from a structure theorem.
For real side lengths N, use ok i k := (k : ℝ) ≤ N i. -/
structure IsBox (P : Finset G) (H : Subgroup G) (v : Fin r → G)
    (ok : Fin r → ℕ → Prop) : Prop where
  zero : ∀ i, ok i 0
  lower : ∀ i a b, a ≤ b → ok i b → ok i a
  normalizes : ∀ i, v i ∈ Subgroup.normalizer (H : Set G)
  mem : ∀ x : G, x ∈ P ↔ ∃ w : Word r, fits ok w ∧ ∃ h ∈ H, value v w * h = x

variable {P : Finset G} {H : Subgroup G} {v : Fin r → G} {ok : Fin r → ℕ → Prop}

theorem value_append (v : Fin r → G) (w z : Word r) :
    value v (w ++ z) = value v w * value v z := by
  simp only [value, List.map_append, List.prod_append]

theorem uses_append (i : Fin r) (w z : Word r) :
    uses i (w ++ z) = uses i w + uses i z := by
  simp only [uses, List.filter_append, List.length_append]

def reverseSigns : Word r → Word r
  | [] => []
  | (i,b)::w => reverseSigns w ++ [(i,!b)]

private theorem inv_word (v : Fin r → G) (w : Word r) :
    value v (reverseSigns w) = (value v w)⁻¹ ∧
    ∀ i, uses i (reverseSigns w) = uses i w := by
  induction w with
  | nil => simp [reverseSigns, value]
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    rw [reverseSigns, value_append, ih.1]
    constructor
    · cases b <;> simp [value, mul_inv_rev]
    · intro i
      rw [uses_append, ih.2]
      by_cases h : j = i <;> simp [uses, h]

theorem IsBox.inv_mem (h : IsBox P H v ok) (x : G) (hx : x ∈ P) : x⁻¹ ∈ P := by
  obtain ⟨w,hw,k,hk,rfl⟩ := (h.mem x).mp hx
  have hn : value v w ∈ Subgroup.normalizer (H : Set G) := by
    clear hw hx
    induction w with
    | nil => exact (Subgroup.normalizer _).one_mem
    | cons a w ih =>
      obtain ⟨i,b⟩ := a
      apply (Subgroup.normalizer _).mul_mem _ ih
      cases b
      · exact (Subgroup.normalizer _).inv_mem (h.normalizes i)
      · exact h.normalizes i
  obtain ⟨e,u⟩ := inv_word v w
  apply (h.mem _).mpr
  refine ⟨reverseSigns w,?_,value v w * k⁻¹ * (value v w)⁻¹,?_,?_⟩
  · intro i
    rw [u]
    exact hw i
  · exact ((Subgroup.mem_normalizer_iff.mp hn) k⁻¹).mp (H.inv_mem hk)
  · rw [e, ← mul_assoc, inv_mul_cancel_left, mul_inv_rev]

theorem IsBox.kernel_subset (h : IsBox P H v ok) : (H : Set G) ⊆ P := by
  intro k hk
  exact (h.mem k).mpr ⟨[],h.zero,k,hk,one_mul _⟩

/-- A shortest admissible word for a point in P has pairwise distinct
prefix products in P. The final kernel element does not change on deletion. -/
theorem IsBox.short_word (h : IsBox P H v ok) (x : G) (hx : x ∈ P) :
    ∃ w : Word r, w.length < P.card ∧ fits ok w ∧ ∃ k ∈ H, value v w * k = x := by
  classical
  obtain ⟨w₀,hw₀,k,hk,e₀⟩ := (h.mem x).mp hx
  have ex : ∃ n : ℕ, ∃ w : Word r, w.length = n ∧ fits ok w ∧ value v w * k = x :=
    ⟨_,w₀,rfl,hw₀,e₀⟩
  obtain ⟨w,hw,hw',e⟩ := Nat.find_spec ex
  refine ⟨w,?_,hw',k,hk,e⟩
  have nodup (a b : ℕ) (hab : a < b) (hb : b ≤ w.length)
      (he : value v (w.take a) = value v (w.take b)) : False := by
    let z := w.take a ++ w.drop b
    have hz : fits ok z := by
      intro i
      have h1 : uses i (w.take a) ≤ uses i (w.take b) := by
        have e' := congrArg (uses i) (List.take_append_drop a (w.take b))
        rw [uses_append, List.take_take, Nat.min_eq_left hab.le] at e'
        omega
      have h2 := congrArg (uses i) (List.take_append_drop b w)
      rw [uses_append] at h2
      apply h.lower _ _ _ _ (hw' i)
      unfold z
      rw [uses_append]
      omega
    have ez : value v z * k = x := by
      unfold z
      rw [value_append, he, ← value_append, List.take_append_drop, e]
    have hlen : Nat.find ex ≤ z.length := Nat.find_min' ex ⟨z,rfl,hz,ez⟩
    simp only [z, List.length_append, List.length_take, List.length_drop] at hlen
    omega
  suffices (range (w.length+1)).card ≤ P.card by
    rw [card_range] at this
    omega
  apply card_le_card_of_injOn (fun a => value v (w.take a))
  · intro a _
    apply (h.mem _).mpr
    refine ⟨w.take a,?_,1,H.one_mem,mul_one _⟩
    intro i
    have h1 := congrArg (uses i) (List.take_append_drop a w)
    rw [uses_append] at h1
    apply h.lower _ _ _ _ (hw' i)
    omega
  · intro a ha b hb he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    rcases lt_trichotomy a b with hlt|heq|hgt
    · exact (nodup a b hlt (by omega) he).elim
    · exact heq
    · exact (nodup b a hgt (by omega) he.symm).elim


variable [Fintype G] {B : ℕ}

/-- The input data for the decoder are H, r signed generators and r bounded
integer budgets. The definition imposes no test for normality. -/
noncomputable def decode (H : Subgroup G) (v : Fin r → G) (b : Fin r → Fin (B+1)) :
    Finset G := by
  classical
  exact univ.filter fun x => ∃ w : Word r,
    fits (fun i n => n ≤ (b i).val) w ∧ ∃ k ∈ H, value v w * k = x

theorem mem_decode (H : Subgroup G) (v : Fin r → G) (b : Fin r → Fin (B+1)) (x : G) :
    x ∈ decode H v b ↔ ∃ w : Word r,
      fits (fun i n => n ≤ (b i).val) w ∧ ∃ k ∈ H, value v w * k = x := by
  classical
  simp only [decode, mem_filter, mem_univ, true_and]

/-- Real side lengths can be replaced by bounded integers without changing P. -/
theorem IsBox.encode (h : IsBox P H v ok) (hB : P.card ≤ B) :
    ∃ b : Fin r → Fin (B+1), decode H v b = P := by
  classical
  let b (i : Fin r) : Fin (B+1) :=
    ⟨Nat.findGreatest (ok i) B,Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩
  refine ⟨b,?_⟩
  ext x
  rw [mem_decode]
  constructor
  · rintro ⟨w,hw,k,hk,e⟩
    refine (h.mem x).mpr ⟨w,?_,k,hk,e⟩
    intro i
    exact h.lower i _ _ (hw i) (Nat.findGreatest_spec (Nat.zero_le B) (h.zero i))
  · intro hx
    obtain ⟨w,hlen,hw,k,hk,e⟩ := h.short_word x hx
    refine ⟨w,?_,k,hk,e⟩
    intro i
    have hu : uses i w ≤ w.length := List.length_filter_le _ _
    exact Nat.le_findGreatest (hu.trans (hlen.le.trans hB)) (hw i)

noncomputable def rankPool (kernels : Finset (Subgroup G)) (r B : ℕ) :
    Finset (Finset G) := by
  classical
  let codes := (univ : Finset (Fin r → G)) ×ˢ (univ : Finset (Fin r → Fin (B+1)))
  exact (kernels ×ˢ codes).image fun c => decode c.1 c.2.1 c.2.2

private theorem rankPool_card (kernels : Finset (Subgroup G)) (r B : ℕ) :
    (rankPool kernels r B).card ≤ kernels.card * (Fintype.card G * (B+1))^r := by
  classical
  unfold rankPool
  refine card_image_le.trans_eq ?_
  simp only [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, mul_pow]

/-- A preassigned pool of candidate boxes, independent of any group subset A. -/
noncomputable def pool (kernels : Finset (Subgroup G)) (rank B : ℕ) : Finset (Finset G) := by
  classical
  exact (range (rank+1)).biUnion fun r => rankPool kernels r B

theorem pool_card (kernels : Finset (Subgroup G)) (rank B : ℕ) :
    (pool kernels rank B).card ≤
      (rank+1) * (kernels.card * (Fintype.card G * (B+1))^rank) := by
  classical
  unfold pool
  apply card_biUnion_le.trans
  have hpos : 0 < Fintype.card G * (B+1) :=
    Nat.mul_pos Fintype.card_pos (Nat.succ_pos _)
  calc
    _ ≤ ∑ _ ∈ range (rank+1), kernels.card * (Fintype.card G * (B+1))^rank := by
      apply sum_le_sum
      intro r hr
      exact (rankPool_card kernels r B).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hpos (Nat.le_of_lt_succ (mem_range.mp hr))))
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), card_range]

theorem IsBox.mem_pool (h : IsBox P H v ok) (hB : P.card ≤ B)
    {kernels : Finset (Subgroup G)} {rank : ℕ} (hk : H ∈ kernels) (hr : r ≤ rank) :
    P ∈ pool kernels rank B := by
  classical
  obtain ⟨b,e⟩ := h.encode hB
  unfold pool
  apply mem_biUnion.mpr
  refine ⟨r,mem_range.mpr (Nat.lt_succ_of_le hr),?_⟩
  unfold rankPool
  exact mem_image.mpr ⟨(H,v,b),mem_product.mpr
    ⟨hk,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,e⟩


variable [DecidableEq G]

/-- The precise part of a structural theorem used below. The function
is an explicit hypothesis. Its constants can be taken at one fixed
approximation parameter, without any choice uniform over input groups. -/
def StructureInput (G : Type*) [Group G] [DecidableEq G] (k rank mult : ℕ) : Prop :=
  ∀ R : Finset G, IsApproximateGroup R k →
    ∃ P W : Finset G, P ⊆ power R 4 ∧ R ⊆ times W P ∧ W.card ≤ mult ∧
      ∃ r ≤ rank, ∃ (H : Subgroup G) (v : Fin r → G) (ok : Fin r → ℕ → Prop),
        IsBox P H v ok

/-- It suffices to have a list containing every subgroup of order at most B. -/
def CoversKernels (kernels : Finset (Subgroup G)) (B : ℕ) : Prop :=
  ∀ H : Subgroup G, ∀ T : Finset G, (H : Set G) ⊆ T → T.card ≤ B → H ∈ kernels

/-- The public sets D = PP⁻¹. The filter is needed for the size bound on
every output, since many syntactically valid codes may be irrelevant. -/
noncomputable def errorPool (kernels : Finset (Subgroup G)) (rank B : ℕ) :
    Finset (Finset G) :=
  ((pool kernels rank B).filter (fun P => P.card ≤ B)).image
    (fun P => times P (P.image Inv.inv))

theorem errorPool_card (kernels : Finset (Subgroup G)) (rank B : ℕ) :
    (errorPool kernels rank B).card ≤
      (rank+1) * (kernels.card * (Fintype.card G * (B+1))^rank) :=
  card_image_le.trans ((card_filter_le _ _).trans (pool_card kernels rank B))

theorem errorPool_size {kernels : Finset (Subgroup G)} {rank : ℕ}
    {D : Finset G} (hd : D ∈ errorPool kernels rank B) : D.card ≤ B^2 := by
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hd
  have hp' := (mem_filter.mp hp).2
  unfold times
  apply card_image_le.trans
  rw [card_product, pow_two]
  exact Nat.mul_le_mul hp' (card_image_le.trans hp')

/-- Conditional on the explicit word-box input and the kernel list,
one pool works for all A of one-sided doubling at most K and
size at most B/(256 K¹⁵). There is no normalizer condition on the centers. -/
theorem small_doubling_partition {kernels : Finset (Subgroup G)} {K rank mult : ℕ}
    (hstruct : StructureInput G (129*K^10) rank mult)
    (hkernels : CoversKernels kernels B) (A : Finset G) (hA : 0 < A.card)
    (hK : 0 < K) (small : (delta A).card ≤ K*A.card)
    (hsize : 256*K^15*A.card ≤ B) :
    ∃ D ∈ errorPool kernels rank B, ∃ rep : ↥A → ↥A,
      (∀ a, rep (rep a) = rep a) ∧ (univ.image rep).card ≤ 4*K^3*mult ∧
      ∀ a, a.val * (rep a).val⁻¹ ∈ D := by
  have hR := (from_small_doubling A K hA hK small).1
  obtain ⟨P,W,hP,hcover,hW,r,hr,H,v,ok,hbox⟩ := hstruct _ hR
  obtain ⟨hP',_,rep,hid,hnum,hdiff⟩ :=
    partition_from_structure A K hA hK small W P hbox.inv_mem hcover hP
  have hB := hP'.trans hsize
  have hmem := hbox.mem_pool hB (hkernels H P hbox.kernel_subset hB) hr
  refine ⟨times P (P.image Inv.inv),?_,rep,hid,hnum.trans (Nat.mul_le_mul_left _ hW),hdiff⟩
  exact mem_image.mpr ⟨P,mem_filter.mpr ⟨hmem,hB⟩,rfl⟩

end Ramsey.Words
