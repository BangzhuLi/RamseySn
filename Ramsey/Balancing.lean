module

public import Ramsey.Aggregation
public import Ramsey.Frequencies

@[expose] public section

/-!
# Simultaneous balancing of low-frequency weights

Assign each input independently and uniformly to a block. For any block
and column the product of `1 + weight / u` over its inputs serves as
an exponential potential. The entire argument is finite. The bound
on the moment involves only integer powers, with no asymptotic notation.
-/

namespace Ramsey.Balancing

open Finset Ramsey.Aggregation

noncomputable section

def factor (u w : ℕ) : ℝ := 1 + (w : ℝ) / u

private lemma factor_nonneg (u w : ℕ) : 0 ≤ factor u w :=
  add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- AM–GM on `w` copies of two and `u-w` copies of one. -/
private lemma factor_pow (u w : ℕ) (hu : 0 < u) (hw : w ≤ u) :
    (2 : ℝ) ^ w ≤ factor u w ^ u := by
  let f : Fin w ⊕ Fin (u - w) → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
  have hcard : Fintype.card (Fin w ⊕ Fin (u - w)) = u := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have ha : 0 < factor u w := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Nat.cast_nonneg _) hu'.le)
  have hsum : ∑ i, f i = (u : ℝ) * factor u w := by
    rw [Fintype.sum_sum_type]
    simp [f, Nat.cast_sub hw, factor, mul_add, mul_div_cancel₀ _ hu'.ne']
    ring
  have hp : ∏ i, f i = (2 : ℝ) ^ w := by
    rw [Fintype.prod_sum_type]
    simp [f]
  have hnorm : ∑ i, f i / factor u w ≤ (univ : Finset (Fin w ⊕ Fin (u - w))).card := by
    simp only [div_eq_mul_inv, ← sum_mul, hsum, card_univ, hcard, mul_assoc,
      mul_inv_cancel₀ ha.ne', mul_one]
    exact le_rfl
  have h := normalized_amgm univ (fun i ↦ f i / factor u w)
    (fun i _ ↦ div_nonneg (by cases i <;> norm_num [f]) ha.le) hnorm
  rw [prod_div_distrib, hp, prod_const, card_univ, hcard, div_le_iff₀ (pow_pos ha _),
      one_mul] at h
  exact h

private lemma bernoulli (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    1 + (n : ℝ) * a ≤ (1 + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg zero_le_one ha)
    have h' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg ha ha)
    linarith

/-- Expected factor bound per unit of weight, with `q` blocks. -/
def base (q u : ℕ) : ℝ := 1 + 1 / (u : ℝ) / q

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [DecidableEq X] [DecidableEq S] [Nonempty S]

omit [Nonempty S] in
def potential (u : ℕ) (w : X → ℕ) (b : S) (f : X → S) : ℝ :=
  ∏ x with f x = b, factor u (w x)

omit [DecidableEq X] [Nonempty S] [Fintype S] in
private lemma potential_nonneg (u : ℕ) (w : X → ℕ) (b : S) (f : X → S) :
    0 ≤ potential u w b f :=
  prod_nonneg_real _ _ (fun _ _ ↦ factor_nonneg _ _)

omit [DecidableEq X] [Nonempty S] [Fintype S] in
private lemma load_le_potential (u : ℕ) (hu : 0 < u) (w : X → ℕ)
    (hw : ∀ x, w x ≤ u) (b : S) (f : X → S) :
    (2 : ℝ) ^ (∑ x with f x = b, w x) ≤ potential u w b f ^ u := by
  unfold potential
  rw [← prod_pow_eq_pow_sum, ← prod_pow]
  exact prod_mono_real _ (fun _ _ ↦ pow_nonneg (by norm_num) _)
    (fun x _ ↦ factor_pow u (w x) hu (hw x))

private lemma one_input (u w : ℕ) (b : S) :
    (∑ j : S, if j = b then factor u w else 1) ≤
      (Fintype.card S : ℝ) * base (Fintype.card S) u ^ w := by
  let q : ℝ := Fintype.card S
  have hq : 0 < q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α := S)
  have hfactor : ∀ j : S, (if j = b then factor u w else 1) =
      1 + if j = b then (w : ℝ) / u else 0 := by
    intro j
    split <;> simp [factor]
  simp_rw [hfactor]
  rw [sum_add_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ite_true]
  change q + (w : ℝ) / u ≤ q * (1 + 1 / (u : ℝ) / q) ^ w
  have ha : 0 ≤ 1 / (u : ℝ) / q :=
    div_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) hq.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bernoulli _ ha w) hq.le)
  rw [mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ hq.ne', ← mul_div_assoc, mul_one]

private lemma column_moment (u m : ℕ) (w : X → ℕ) (hm : ∑ x, w x ≤ m) (b : S) :
    ∑ f : X → S, potential u w b f ≤
      (Fintype.card (X → S) : ℝ) * base (Fintype.card S) u ^ m := by
  let g : X → S → ℝ := fun x j ↦ if j = b then factor u (w x) else 1
  have hpos : ∀ x j, 0 ≤ g x j := by
    intro x j
    dsimp [g]
    split
    · exact factor_nonneg _ _
    · exact zero_le_one
  have hbase : 1 ≤ base (Fintype.card S) u := by
    exact le_add_of_nonneg_right (div_nonneg
      (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  calc
    _ = ∑ f : X → S, ∏ x, g x (f x) := by
      apply sum_congr rfl
      intro f _
      exact prod_filter _ _
    _ = ∏ x, ∑ j, g x j := (Fintype.prod_sum g).symm
    _ ≤ ∏ x, (Fintype.card S : ℝ) * base (Fintype.card S) u ^ w x :=
      prod_mono_real _ (fun x _ ↦ sum_nonneg fun j _ ↦ hpos x j) (fun x _ ↦ one_input u (w x) b)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, Fintype.card_fun,
        Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hm)
        (pow_nonneg (Nat.cast_nonneg _) _)

/-- A numerical condition sufficient for a common block assignment.
Here `n` is the number of columns, `q` the number of blocks, `u` the
maximum entry and `m` a uniform bound on column sums. -/
def feasible (n q u m r : ℕ) : Prop :=
  ((n : ℝ) * q * base q u ^ m) ^ u < (2 : ℝ) ^ (r + 1)

/-- Weighted simultaneous balancing. No independence across the different
column constraints is required. -/
theorem simultaneous (w : X → Y → ℕ) (u m r : ℕ) (hu : 0 < u)
    (hw : ∀ x y, w x y ≤ u) (hm : ∀ y, ∑ x, w x y ≤ m)
    (hnum : feasible (Fintype.card Y) (Fintype.card S) u m r) :
    ∃ f : X → S, ∀ b y, (∑ x with f x = b, w x y) ≤ r := by
  let B := (Fintype.card Y : ℝ) * Fintype.card S * base (Fintype.card S) u ^ m
  let p := fun (y : Y) (b : S) (f : X → S) ↦ potential u (fun x ↦ w x y) b f
  have hsum : (∑ f, ∑ y, ∑ b, p y b f) ≤ ∑ _f : X → S, B := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _y : Y, ∑ _b : S, (Fintype.card (X → S) : ℝ) * base (Fintype.card S) u ^ m := by
        apply sum_le_sum
        intro y _
        rw [sum_comm]
        exact sum_le_sum (fun b _ ↦ column_moment u m _ (hm y) b)
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, B]
        ring
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le univ_nonempty hsum
  refine ⟨f, ?_⟩
  intro b y
  have hpos : ∀ y b, 0 ≤ p y b f := fun _ _ ↦ potential_nonneg _ _ _ _
  have hp : p y b f ≤ B := by
    refine le_trans ?_ hf
    exact le_trans (single_le_sum (fun b' _ ↦ hpos y b') (mem_univ b))
      (single_le_sum (fun y' _ ↦ sum_nonneg (fun b' _ ↦ hpos y' b')) (mem_univ y))
  by_contra hbad
  have hlarge : r + 1 ≤ ∑ x with f x = b, w x y := Nat.lt_of_not_ge hbad
  have haux := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlarge
  have hpow := pow_le_pow_left₀ (hpos y b) hp u
  exact (not_le.mpr hnum) (haux.trans
    ((load_le_potential u hu (fun x ↦ w x y) (fun x ↦ hw x y) b f).trans hpow))

/-- Application to frequency arrays of permutations. Simultaneously
caps every low block weight and obtains the exact cover. -/
theorem balanced_cover (A : Finset (Equiv.Perm X)) (u r : ℕ) (hu : 0 < u)
    (hnum : feasible (Fintype.card X) (Fintype.card S) u A.card r) :
    ∃ block : X → S, (∀ b y, Frequencies.low A block u b y ≤ r) ∧
      ∀ y, #{a | y ∈ Frequencies.selected A block u r a} = A.card := by
  let w := fun x y ↦ if u ≤ Frequencies.weight A x y then 0 else Frequencies.weight A x y
  have hw : ∀ x y, w x y ≤ u := by
    intro x y
    dsimp only [w]
    split <;> omega
  have hm : ∀ y, ∑ x, w x y ≤ A.card := by
    intro y
    rw [← Frequencies.column_sum A y]
    apply sum_le_sum
    intro x _
    dsimp only [w]
    split <;> simp
  obtain ⟨block, hb⟩ := simultaneous (S := S) w u A.card r hu hw hm hnum
  exact ⟨block, hb, Frequencies.exact_cover A block u r hb⟩

/-- Elementary substitute for an exponential estimate on the unit interval. -/
private lemma power_quadratic (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (hk : (k : ℝ) * a ≤ 1) :
    (1 + a) ^ k ≤ 1 + (k : ℝ) * a + ((k : ℝ) * a)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    have ht : (k : ℝ) * a ≤ 1 := by linarith
    have h₁ := mul_le_mul_of_nonneg_right (ih ht) (add_nonneg zero_le_one ha)
    have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha) ha)
      (sub_nonneg.mpr ht)
    rw [pow_succ]
    linarith [sq_nonneg a]

/-- Bound the moment per `u*q` units of mass without logarithms. -/
theorem base_pow (q u : ℕ) (hq : 0 < q) (hu : 0 < u) : base q u ^ (u*q) ≤ 3 := by
  have ht : 0 < ((u*q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hu hq
  have he : ((u*q : ℕ) : ℝ) * ((1 : ℝ) / u / q) = 1 := by
    rw [← div_mul_eq_div_div, ← Nat.cast_mul]
    exact mul_div_cancel₀ _ ht.ne'
  have ha : 0 ≤ (1 : ℝ) / u / q :=
    div_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  unfold base
  refine (power_quadratic _ ha _ he.le).trans ?_
  rw [he]
  norm_num

/-- A purely integer sufficient criterion for the floor cutoff in the
paper. Any `e` with `n*q ≤ 2^e` may be used. -/
theorem feasible_of_bits (n q u m e : ℕ) (hq : 0 < q) (hu : 0 < u)
    (hn : n*q ≤ 2^e) (hm : 3*e*u*q ≤ m) :
    feasible n q u m (2*m/q) := by
  have hn' : (n : ℝ) * q ≤ 2^e := by exact_mod_cast hn
  have hc : 0 ≤ (n : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hb : 0 ≤ base q u := add_nonneg zero_le_one (div_nonneg
    (div_nonneg zero_le_one (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hnq : ((n : ℝ) * q) ^ (u*q) ≤ (4/3 : ℝ) ^ m := by
    calc
      _ ≤ ((2 : ℝ)^e) ^ (u*q) := pow_le_pow_left₀ hc hn' _
      _ = (2 : ℝ) ^ (e*(u*q)) := (pow_mul _ _ _).symm
      _ ≤ ((4/3 : ℝ)^3) ^ (e*(u*q)) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by simpa only [mul_assoc] using hm)
  have hbase : (base q u ^ m) ^ (u*q) ≤ (3 : ℝ) ^ m := by
    rw [← pow_mul, Nat.mul_comm m, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hb _) (base_pow q u hq hu) _
  unfold feasible
  apply lt_of_pow_lt_pow_left₀ q (pow_nonneg (by norm_num) _)
  rw [← pow_mul, mul_pow, ← pow_mul (2 : ℝ) _ q]
  calc
    _ ≤ (4/3 : ℝ) ^ m * 3 ^ m :=
      mul_le_mul hnq hbase (pow_nonneg (pow_nonneg hb _) _) (pow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (2*m) := by
      rw [← mul_pow, pow_mul]
      norm_num
    _ < (2 : ℝ) ^ ((2*m/q+1)*q) := pow_lt_pow_right₀ (by norm_num) (by
      rw [Nat.mul_comm _ q]
      exact Nat.lt_mul_div_succ (2*m) hq)

/-- Concrete balanced partition at the cutoff used for threshold messages. -/
theorem balanced_cover_of_bits (A : Finset (Equiv.Perm X)) (u e : ℕ) (hu : 0 < u)
    (hn : Fintype.card X * Fintype.card S ≤ 2^e)
    (hm : 3*e*u*Fintype.card S ≤ A.card) :
    ∃ block : X → S, (∀ b y, Frequencies.low A block u b y ≤ 2*A.card/Fintype.card S) ∧
      ∀ y, #{a | y ∈ Frequencies.selected A block u (2*A.card/Fintype.card S) a} =
        A.card :=
  balanced_cover A u _ hu (feasible_of_bits _ _ _ _ e Fintype.card_pos hu hn hm)

end

end Ramsey.Balancing
