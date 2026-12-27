module
public import EffectiveBGT.Rescale

@[expose] public noncomputable section
namespace BGT.Local
open Classical Finset
variable {G : Type} {L : Local G} {r : ℕ}

def expCost (m : Fin r → ℝ) (n : Fin r → ℤ) := ∑ i, |(n i:ℝ)| * m i

def sequence (L : Local G) (g : Fin r → G) (n : Fin r → ℤ) :=
  (ordered n).map (L.readLetter g)

abbrev initVec {X : Type} (f : Fin (r+1) → X) : Fin r → X := fun i => f i.castSucc
abbrev snoc {X : Type} (f : Fin r → X) (x : X) : Fin (r+1) → X :=
  Fin.snoc (α := fun _ => X) f x

@[simp] theorem initVec_snoc {X : Type} (f : Fin r → X) (x : X) : initVec (snoc f x) = f := by
  funext i
  simp [initVec,snoc]

theorem expCost_succ (m : Fin (r+1) → ℝ) (n : Fin (r+1) → ℤ) :
    expCost m n = expCost (initVec m) (initVec n) +
      |(n (Fin.last r):ℝ)| * m (Fin.last r) := Fin.sum_univ_castSucc _

theorem expCost_nn {m : Fin r → ℝ} (pos : ∀ i, 0 < m i) (n : Fin r → ℤ) :
    0 ≤ expCost m n := sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (pos i).le)

theorem expCost_entry {m : Fin r → ℝ} (pos : ∀ i, 0 < m i) (n : Fin r → ℤ) (i : Fin r) :
    |(n i:ℝ)| * m i ≤ expCost m n :=
  single_le_sum (f := fun j => |(n j:ℝ)| * m j)
    (fun j _ => mul_nonneg (abs_nonneg _) (pos j).le) (mem_univ i)

theorem ordered_count (n : Fin r → ℤ) (i : Fin r) :
    ((ordered n).filter (fun a => a.1 == i)).length = (n i).natAbs := by
  rw [← List.countP_eq_length_filter,ordered,List.countP_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange r),List.toFinset_finRange]
  simp [List.countP_replicate]

theorem ordered_fits {N : Fin r → ℝ} {n : Fin r → ℤ} :
    Fits N (ordered n) ↔ ∀ i, |(n i:ℝ)| ≤ N i := by
  simp only [Fits,ordered_count,Nat.cast_natAbs,Int.cast_abs]

theorem sequence_eq (L : Local G) (g : Fin r → G) (n : Fin r → ℤ) :
    L.sequence g n = (List.finRange r).flatMap (fun i => L.block (g i) (n i)) := by
  simp [sequence,ordered,List.map_flatMap,List.map_replicate,readLetter,block]

theorem sequence_succ (L : Local G) (g : Fin (r+1) → G) (n : Fin (r+1) → ℤ) :
    L.sequence g n = L.sequence (initVec g) (initVec n) ++
      L.block (g (Fin.last r)) (n (Fin.last r)) := by
  rw [sequence_eq,sequence_eq,List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem weight_letters (d : Fin r → ℝ) (w : Word r) :
    weightSum (fun a : Letter r => d a.1) w =
      ∑ i, (((w.filter (fun a => a.1 == i)).length:ℝ) * d i) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [weightSum_cons,ih]
    simp only [← List.countP_eq_length_filter,List.countP_cons,Nat.cast_add,add_mul,
      sum_add_distrib,beq_iff_eq]
    simp [ite_mul,add_comm]

namespace Chart
variable {C : Chart L} {g : Fin r → G} {m : Fin r → ℝ}

theorem read_cost (C : Chart L) (g : Fin r → G) (a : Letter r) :
    C.d (L.readLetter g a) = C.d (g a.1) := by unfold readLetter; split <;> simp [C.inv]

theorem word_cost (C : Chart L) (g : Fin r → G) (w : Word r) :
    weightSum C.d (w.map (L.readLetter g)) =
      ∑ i, ((w.filter (fun a => a.1 == i)).length:ℝ) * C.d (g i) := by
  rw [← weight_letters (fun i => C.d (g i)),weightSum,List.map_map]
  simp [weightSum,Function.comp_def,C.read_cost]

theorem fits_cost (C : Chart L) {N : Fin r → ℝ} {w : Word r}
    (fit : Fits N w) {c : ℝ} (le : ∀ i, N i * C.d (g i) ≤ c) :
    weightSum C.d (w.map (L.readLetter g)) ≤ r*c := by
  rw [word_cost]
  simpa using sum_le_sum (s := univ) (fun i _ =>
    (mul_le_mul_of_nonneg_right (fit i) (C.nn (g i))).trans (le i))

theorem sequence_cost (C : Chart L) (b : ∀ i, C.d (g i) ≤ m i) (n : Fin r → ℤ) :
    weightSum C.d (L.sequence g n) ≤ expCost m n := by
  simp only [sequence,word_cost,ordered_count,Nat.cast_natAbs,Int.cast_abs,expCost]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i) (abs_nonneg _)

namespace Direction
variable (U : C.Direction)

def liftGen (g : Fin r → U.Q) : Fin (r+1) → G :=
  snoc (fun i => U.rep (g i)) U.u

@[simp] theorem lift_cast (g : Fin r → U.Q) (i : Fin r) :
    U.liftGen g (Fin.castSucc i) = U.rep (g i) := by simp [liftGen,snoc]

@[simp] theorem lift_last (g : Fin r → U.Q) :
    U.liftGen g (Fin.last r) = U.u := by simp [liftGen,snoc]

theorem lift_length (g : Fin r → U.Q) (i : Fin r) :
    C.d (U.rep (g i)) ≤ U.nextChart.d (g i) := by
  change _ ≤ U.norm _
  linarith [C.nn (U.rep (g i)),U.norm_lower (g i)]

theorem pi_read (g : Fin r → U.Q) (a : Letter r) :
    U.pi (L.readLetter (fun i => U.rep (g i)) a) = U.quotient.readLetter g a := by
  unfold readLetter
  split
  · exact U.pi_rep _
  exact (U.flip_pi (U.small_rep _)).symm.trans (congrArg U.flip (U.pi_rep _))

/-- The inverse letter is always the inverse of the fixed lift of the
positive generator. No shortest lift is selected for a negative letter. -/
theorem pi_sequence (g : Fin r → U.Q) (n : Fin r → ℤ)
    (le : weightSum C.d (L.sequence (fun i => U.rep (g i)) n) ≤ 1/20000) :
    U.pi (L.val (L.sequence (fun i => U.rep (g i)) n)) =
      U.quotient.val (U.quotient.sequence g n) := by
  rw [← U.pi_word _ le]
  simp only [sequence,List.map_map,Function.comp_def,U.pi_read]

theorem sequence_snoc (g : Fin r → U.Q) (n : Fin (r+1) → ℤ) :
    L.sequence (U.liftGen g) n =
      L.sequence (fun i => U.rep (g i)) (initVec n) ++ L.block U.u (n (Fin.last r)) := by
  rw [sequence_succ,lift_last]
  simp only [liftGen,initVec_snoc]

end Direction
end Chart
end BGT.Local
