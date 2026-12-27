module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# From one-sided doubling to a quantitative approximate group

For a nonempty finite subset A of an arbitrary group with |A⁻¹A| ≤ K|A|,
define S by the popularity of *right* differences ab⁻¹. We prove bounds for
every power of S and for SA. Two packings then give an explicit approximate
group R = S² and a cover of A. All constants are integers.

The final step also turns any left cover of R by translates of a symmetric
set P into a partition of A with representatives in A and errors in PP⁻¹.
-/

namespace Ramsey.Growth

open Finset

set_option autoImplicit false

universe u
variable {X : Type*} {G : Type u} [DecidableEq G]

def freq (P : Finset X) (f : X → G) (z : G) : ℕ :=
  (P.filter fun x => f x = z).card

def energy (P : Finset X) (f : X → G) : ℕ :=
  ∑ z ∈ P.image f, freq P f z * freq P f z

theorem sum_fiber (P : Finset X) (f : X → G) (w : G → ℕ) :
    ∑ z ∈ P.image f, freq P f z * w z = ∑ x ∈ P, w (f x) := by
  calc
    _ = ∑ z ∈ P.image f, ∑ x ∈ P with f x = z, w (f x) := by
      apply sum_congr rfl
      intro z _
      have e := sum_eq_card_nsmul (s := P.filter fun x => f x = z)
        (f := fun x => w (f x)) (b := w z)
        (fun x hx => congrArg w (mem_filter.mp hx).2)
      simpa only [freq, nsmul_eq_mul, Nat.cast_id] using e.symm
    _ = _ := sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem f hx) _

theorem sum_freq (P : Finset X) (f : X → G) :
    ∑ z ∈ P.image f, freq P f z = P.card := by
  simpa using sum_fiber P f (fun _ => 1)

theorem collisions (P : Finset X) (f : X → G) :
    energy P f = ∑ x ∈ P, ∑ y ∈ P, if f y = f x then 1 else 0 := by
  unfold energy
  rw [sum_fiber P f (freq P f)]
  simp only [freq, card_filter]

private theorem permute (A : Finset X) (f : X → X → X → X → ℕ) :
    ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ d ∈ A, f a b c d =
    ∑ c ∈ A, ∑ a ∈ A, ∑ d ∈ A, ∑ b ∈ A, f a b c d := by
  calc
    _ = ∑ a ∈ A, ∑ c ∈ A, ∑ b ∈ A, ∑ d ∈ A, f a b c d := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro a _
      rw [sum_comm]

private theorem nat_cauchy (S : Finset X) (f : X → ℕ) :
    (∑ i ∈ S, f i) * (∑ i ∈ S, f i) ≤ S.card * (∑ i ∈ S, f i * f i) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, 2 * (f i * f j) := by
      rw [sum_mul_sum]
      simp only [mul_sum]
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (f i * f i + f j * f j) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rcases Nat.le_total (f i) (f j) with h | h
      · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
        rw [hn]
        nlinarith
      · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
        rw [hn]
        nlinarith
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
      ring

variable [Group G]

def leftDiff (x : G × G) := x.1⁻¹ * x.2
def rightDiff (x : G × G) := x.1 * x.2⁻¹

def popular (A : Finset G) (K : ℕ) :=
  ((A ×ˢ A).image rightDiff).filter
    (fun z => A.card ≤ 2 * K * freq (A ×ˢ A) rightDiff z)

theorem energy_eq (A : Finset G) :
    energy (A ×ˢ A) rightDiff = energy (A ×ˢ A) leftDiff := by
  have eq (a b c d : G) : c * d⁻¹ = a * b⁻¹ ↔ d⁻¹ * b = c⁻¹ * a := by
    rw [eq_comm, mul_inv_eq_iff_eq_mul, eq_comm (a := d⁻¹ * b),
        inv_mul_eq_iff_eq_mul, mul_assoc]
  simp only [collisions, sum_product, rightDiff, leftDiff, eq]
  exact permute A (fun a b c d => if d⁻¹ * b = c⁻¹ * a then 1 else 0)

theorem freq_le (A : Finset G) (z : G) :
    freq (A ×ˢ A) rightDiff z ≤ A.card := by
  apply card_le_card_of_injOn Prod.snd
  · intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).2
  · intro x hx y hy e
    apply Prod.ext _ e
    have h₁ := mul_inv_eq_iff_eq_mul.mp (mem_filter.mp hx).2
    have h₂ := mul_inv_eq_iff_eq_mul.mp (mem_filter.mp hy).2
    exact h₁.trans ((congrArg (z * ·) e).trans h₂.symm)

theorem energy_lower (A : Finset G) (K : ℕ) (hA : 0 < A.card)
    (h : ((A ×ˢ A).image leftDiff).card ≤ K * A.card) :
    A.card * A.card * A.card ≤ K * energy (A ×ˢ A) rightDiff := by
  rw [energy_eq]
  have cs := nat_cauchy ((A ×ˢ A).image leftDiff) (freq (A ×ˢ A) leftDiff)
  rw [sum_freq, card_product] at cs
  apply Nat.le_of_mul_le_mul_right _ hA
  calc
    _ = (A.card * A.card) * (A.card * A.card) := by ac_rfl
    _ ≤ (K * A.card) * energy (A ×ˢ A) leftDiff :=
      cs.trans (Nat.mul_le_mul_right _ h)
    _ = _ := by ac_rfl


private theorem pointwise (r m K : ℕ) (hr : r ≤ m) :
    2 * K * (r * r) ≤ m * r + if m ≤ 2 * K * r then 2 * K * (m * m) else 0 := by
  split
  · exact Nat.le_add_left _ _ |>.trans' (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr hr))
  · rename_i hm
    rw [Nat.add_zero, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_of_not_le hm)

theorem popular_lower (A : Finset G) (K : ℕ) (hA : 0 < A.card)
    (h : ((A ×ˢ A).image leftDiff).card ≤ K * A.card) :
    A.card ≤ 2 * K * (popular A K).card := by
  have upper : 2 * K * energy (A ×ˢ A) rightDiff ≤
      A.card * (A.card * A.card) + (popular A K).card * (2 * K * (A.card * A.card)) := by
    let r := freq (A ×ˢ A) rightDiff
    let R := (A ×ˢ A).image rightDiff
    calc
      _ = ∑ z ∈ R, 2 * K * (r z * r z) := mul_sum _ _ _
      _ ≤ ∑ z ∈ R, (A.card * r z +
          if A.card ≤ 2 * K * r z then 2 * K * (A.card * A.card) else 0) :=
        sum_le_sum (fun z _ => pointwise _ _ _ (freq_le A z))
      _ = _ := by
        unfold R r popular
        rw [sum_add_distrib, ← mul_sum, sum_freq, card_product,
            ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
  have low := Nat.mul_le_mul_left 2 (energy_lower A K hA h)
  rw [← Nat.mul_assoc 2 K] at low
  have h' := low.trans upper
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hA hA)
  apply Nat.le_of_add_le_add_left (a := A.card * (A.card * A.card))
  rw [Nat.mul_assoc A.card A.card A.card, Nat.two_mul (A.card * _)] at h'
  exact h'.trans_eq (by ac_rfl)

theorem one_mem_popular (A : Finset G) (K : ℕ) (hA : 0 < A.card) (hK : 0 < K) :
    1 ∈ popular A K := by
  have hd (x : G) (hx : x ∈ A) :
      (x,x) ∈ (A ×ˢ A).filter (fun p => rightDiff p = 1) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩, mul_inv_cancel _⟩
  have hf : A.card ≤ freq (A ×ˢ A) rightDiff 1 := by
    apply card_le_card_of_injOn (fun x => (x,x))
    · exact fun x hx => hd x hx
    · exact fun _ _ _ _ h => congrArg Prod.fst h
  obtain ⟨x,hx⟩ := card_pos.mp hA
  apply mem_filter.mpr
  constructor
  · obtain ⟨u,v⟩ := mem_filter.mp (hd x hx)
    exact mem_image.mpr ⟨_, u, v⟩
  · exact hf.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem inv_mem_popular (A : Finset G) (K : ℕ) {z : G} (hz : z ∈ popular A K) :
    z⁻¹ ∈ popular A K := by
  have swap (x : G × G) (hx : x ∈ A ×ˢ A) (e : rightDiff x = z) :
      x.swap ∈ (A ×ˢ A).filter (fun p => rightDiff p = z⁻¹) := by
    obtain ⟨u,v⟩ := mem_product.mp hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨v,u⟩, ?_⟩
    rw [← e]
    simp only [rightDiff, Prod.fst_swap, Prod.snd_swap, mul_inv_rev, inv_inv]
  have hf : freq (A ×ˢ A) rightDiff z ≤ freq (A ×ˢ A) rightDiff z⁻¹ := by
    apply card_le_card_of_injOn Prod.swap
    · intro x hx
      exact swap x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    · intro x _ y _ h
      simpa using congrArg Prod.swap h
  obtain ⟨h,t⟩ := mem_filter.mp hz
  obtain ⟨x,hx,e⟩ := mem_image.mp h
  obtain ⟨u,v⟩ := mem_filter.mp (swap x hx e)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,u,v⟩, t.trans (Nat.mul_le_mul_left _ hf)⟩

/-- Finite product set in the stated order. -/
def times (A B : Finset G) : Finset G :=
  (A ×ˢ B).image (fun p => p.1 * p.2)

theorem mem_times {A B : Finset G} {g : G} :
    g ∈ times A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  constructor
  · intro hg
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp hg
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact ⟨a,ha,b,hb,he⟩
  · rintro ⟨a,ha,b,hb,he⟩
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩

omit [Group G] in
/-- Injectivity on X × S expresses that the copies indexed by X are disjoint. -/
private theorem maximal_family (A S : Finset G) (hne : S.Nonempty)
    (f : G → G → G) (hinj : ∀ x, Function.Injective (f x)) :
    ∃ X ⊆ A, X.card * S.card ≤ ((A ×ˢ S).image (fun p => f p.1 p.2)).card ∧
      ∀ a ∈ A, ∃ x ∈ X, ∃ s ∈ S, ∃ t ∈ S, f a s = f x t := by
  classical
  let F : G × G → G := fun p => f p.1 p.2
  let sep (X : Finset G) := Set.InjOn F ↑(X ×ˢ S)
  let choices := A.powerset.filter sep
  have choice_iff (X : Finset G) : X ∈ choices ↔ X ⊆ A ∧ sep X := by
    simp only [choices, mem_filter, mem_powerset]
  have he : choices.Nonempty := by
    refine ⟨∅,(choice_iff _).mpr ⟨empty_subset A,?_⟩⟩
    intro p hp
    exact False.elim (notMem_empty _ (mem_product.mp hp).1)
  obtain ⟨X,hX,hmax⟩ := exists_max_image choices Finset.card he
  obtain ⟨hxa,hsep⟩ := (choice_iff _).mp hX
  refine ⟨X,hxa,?_,?_⟩
  · rw [← card_product]
    exact card_le_card_of_injOn F
      (fun p hp => mem_image.mpr ⟨p,product_subset_product hxa (Subset.refl S) hp,rfl⟩)
      hsep
  intro a ha
  by_cases hx : a ∈ X
  · obtain ⟨s,hs⟩ := hne
    exact ⟨a,hx,s,hs,s,hs,rfl⟩
  by_contra hno
  have hnew : sep (insert a X) := by
    rintro ⟨x,s⟩ hp ⟨y,t⟩ hq hxy
    change f x s = f y t at hxy
    obtain ⟨h1,hs⟩ := mem_product.mp hp
    obtain ⟨h2,ht⟩ := mem_product.mp hq
    change x ∈ insert a X at h1
    change y ∈ insert a X at h2
    rcases mem_insert.mp h1 with he1|hm1 <;> rcases mem_insert.mp h2 with he2|hm2
    · subst x y
      exact Prod.ext rfl (hinj a hxy)
    · subst x
      exact False.elim (hno ⟨y,hm2,s,hs,t,ht,hxy⟩)
    · subst y
      exact False.elim (hno ⟨x,hm1,t,ht,s,hs,hxy.symm⟩)
    · exact hsep (mem_product.mpr ⟨hm1,hs⟩) (mem_product.mpr ⟨hm2,ht⟩) hxy
  have hlt := hmax (insert a X) ((choice_iff _).mpr ⟨insert_subset ha hxa,hnew⟩)
  rw [card_insert_of_notMem hx] at hlt
  omega

/-- Maximal disjoint translates xS.
    The output says A ⊆ X S S⁻¹. -/
theorem cover_left (A S : Finset G) (hne : S.Nonempty) :
    ∃ X ⊆ A, X.card * S.card ≤ (times A S).card ∧
      ∀ a ∈ A, ∃ x ∈ X, ∃ t ∈ S, ∃ s ∈ S, a = x * (t * s⁻¹) := by
  obtain ⟨X,hx,hc,ho⟩ := maximal_family A S hne (fun x s => x * s)
    (fun _ _ _ h => mul_left_cancel h)
  refine ⟨X,hx,hc,?_⟩
  intro a ha
  obtain ⟨x,hx,s,hs,t,ht,h⟩ := ho a ha
  exact ⟨x,hx,t,ht,s,hs,by rw [← mul_assoc, ← h, mul_inv_cancel_right]⟩

/-- Maximal xS. For A = S^j this gives Zⱼ. -/
theorem cover_left_symmetric (A S : Finset G) (hne : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ X ⊆ A, X.card * S.card ≤ (times A S).card ∧ A ⊆ times X (times S S) := by
  obtain ⟨X,hx,hc,ho⟩ := cover_left A S hne
  refine ⟨X,hx,hc,?_⟩
  intro a ha
  obtain ⟨x,hx,t,ht,s,hs,rfl⟩ := ho a ha
  exact mem_times.mpr ⟨x,hx,_,mem_times.mpr ⟨t,ht,s⁻¹,hsym s hs,rfl⟩,rfl⟩

/-- Maximal Sx. The product SA and the cover S²X have opposite orientations. -/
theorem cover_right_symmetric (A S : Finset G) (hne : S.Nonempty)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∃ X ⊆ A, X.card * S.card ≤ (times S A).card ∧ A ⊆ times (times S S) X := by
  obtain ⟨X,hx,hc,ho⟩ := maximal_family A S hne (fun x s => s * x)
    (fun _ _ _ h => mul_right_cancel h)
  refine ⟨X,hx,hc.trans (card_le_card ?_),?_⟩
  · intro g hg
    obtain ⟨⟨a,s⟩,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨ha,hs⟩ := mem_product.mp hp
    exact mem_times.mpr ⟨s,hs,a,ha,rfl⟩
  intro a ha
  obtain ⟨x,hx,s,hs,t,ht,h⟩ := ho a ha
  exact mem_times.mpr ⟨_,mem_times.mpr ⟨s⁻¹,hsym s hs,t,ht,rfl⟩,x,hx,
    by rw [mul_assoc, ← h, inv_mul_cancel_left]⟩


/-- Ordered product sets. The zeroth power is the identity singleton. -/
def power (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n+1 => times S (power S n)

@[simp] theorem power_one (S : Finset G) : power S 1 = S := by
  ext g
  simp [power, mem_times]

private theorem times_assoc (A B C : Finset G) :
    times (times A B) C = times A (times B C) := by
  apply Finset.ext
  intro g
  constructor
  · intro h
    obtain ⟨ab,hab,c,hc,rfl⟩ := mem_times.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_times.mp hab
    exact mem_times.mpr ⟨a,ha,_,mem_times.mpr ⟨b,hb,c,hc,rfl⟩,(mul_assoc a b c).symm⟩
  · intro h
    obtain ⟨a,ha,bc,hbc,rfl⟩ := mem_times.mp h
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_times.mp hbc
    exact mem_times.mpr ⟨_,mem_times.mpr ⟨a,ha,b,hb,rfl⟩,c,hc,mul_assoc a b c⟩

theorem power_add (S : Finset G) (m n : ℕ) :
    power S (m+n) = times (power S m) (power S n) := by
  induction m with
  | zero =>
    ext g
    rw [Nat.zero_add]
    change g ∈ power S n ↔ g ∈ times {1} (power S n)
    simp [mem_times]
  | succ m ih =>
    rw [Nat.succ_add, power, ih, power, times_assoc]

theorem power_mul (S : Finset G) (m n : ℕ) :
    power (power S m) n = power S (m*n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [power, ih, Nat.mul_succ, Nat.add_comm, power_add]

/-- The relevant doubling set is always ordered as A⁻¹A. -/
def delta (A : Finset G) : Finset G := (A ×ˢ A).image leftDiff

/-- A record for a product has a leading letter in A and a suffix in a
finite alphabet B. This lets us induct without needing any list indexing. -/
def readRecord {β : Type*} (d : β → G) (p : G × β) := p.1 * d p.2

/-- Extending a record by a popular factor changes (u, suffix) into
(a, b⁻¹u, suffix). Once the factor ab⁻¹ is fixed, the extension is injective. -/
private theorem extend_record {β : Type*} (A : Finset G) (B : Finset β)
    (d : β → G) (s t : G) :
    freq (A ×ˢ A) rightDiff s * freq (A ×ˢ B) (readRecord d) t ≤
      freq (A ×ˢ (delta A ×ˢ B)) (readRecord (fun p => p.1 * d p.2)) (s*t) := by
  let F (p : (G × G) × (G × β)) := (p.1.1, p.1.2⁻¹ * p.2.1, p.2.2)
  unfold freq
  rw [← card_product]
  apply card_le_card_of_injOn F
  · rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    obtain ⟨h1,hs⟩ := mem_filter.mp h1
    obtain ⟨h2,ht⟩ := mem_filter.mp h2
    obtain ⟨ha,hb⟩ := mem_product.mp h1
    obtain ⟨hu,hv⟩ := mem_product.mp h2
    have hD : b⁻¹ * u ∈ delta A :=
      mem_image.mpr ⟨(b,u),mem_product.mpr ⟨hb,hu⟩,rfl⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hD,hv⟩⟩,?_⟩
    rw [← hs, ← ht]
    simp only [F, readRecord, rightDiff, mul_assoc]
  · rintro ⟨⟨a,b⟩,⟨u,v⟩⟩ hp ⟨⟨a',b'⟩,⟨u',v'⟩⟩ hp' h
    have hs : a * b⁻¹ = s := (mem_filter.mp (mem_product.mp hp).1).2
    have hs' : a' * b'⁻¹ = s := (mem_filter.mp (mem_product.mp hp').1).2
    change (a,b⁻¹ * u,v) = (a',b'⁻¹ * u',v') at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,h1,rfl⟩ := h
    have hb : b = b' := inv_injective (mul_left_cancel (hs.trans hs'.symm))
    subst b'
    have : u = u' := mul_left_cancel h1
    subst u'
    rfl


private theorem power_records (A : Finset G) (K n : ℕ) :
    ∃ (β : Type u) (B : Finset β) (d : β → G),
      B.card = A.card * (delta A).card ^ n ∧
      ∀ x ∈ power (popular A K) (n+1),
        A.card ^ (n+1) ≤ (2*K) ^ (n+1) * freq (A ×ˢ B) (readRecord d) x := by
  induction n with
  | zero =>
    refine ⟨G,A,fun b => b⁻¹,by simp,?_⟩
    intro x hx
    rw [power_one] at hx
    rw [Nat.zero_add, pow_one, pow_one]
    exact (mem_filter.mp hx).2
  | succ n ih =>
    obtain ⟨β,B,d,hB,hfreq⟩ := ih
    refine ⟨G × β,delta A ×ˢ B,fun p => p.1 * d p.2,?_,?_⟩
    · rw [card_product, hB, pow_succ]
      ac_rfl
    intro x hx
    rw [power] at hx
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_times.mp hx
    have high : A.card ≤ 2*K * freq (A ×ˢ A) rightDiff s := (mem_filter.mp hs).2
    rw [pow_succ A.card, pow_succ (2*K)]
    refine (Nat.mul_le_mul (hfreq t ht) high).trans ?_
    rw [mul_mul_mul_comm, mul_comm (freq (A ×ˢ B) (readRecord d) t)]
    exact Nat.mul_le_mul_left _ (extend_record A B d s t)

omit [Group G] in
private theorem total_freq (P : Finset X) (f : X → G) (U : Finset G) :
    ∑ x ∈ U, freq P f x ≤ P.card := by
  have h := sum_fiberwise_eq_sum_filter P U f (fun _ => 1 : X → ℕ)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  unfold freq
  exact h.trans_le (card_le_card (filter_subset _ _))

omit [Group G] in
private theorem count_records (P : Finset X) (f : X → G) (U : Finset G)
    (c d : ℕ) (h : ∀ g ∈ U, c ≤ d * freq P f g) :
    U.card * c ≤ d * P.card := by
  calc
    _ = ∑ _ ∈ U, c := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ g ∈ U, d * freq P f g := sum_le_sum h
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (total_freq P f U)

/-- Arbitrary ordered powers. In particular, the bounds for S⁵ and S⁸
have constants 32 K⁹ and 256 K¹⁵, respectively. -/
theorem power_bound (A : Finset G) (K n : ℕ) (hA : 0 < A.card)
    (small : (delta A).card ≤ K * A.card) :
    (power (popular A K) (n+1)).card ≤ 2^(n+1) * K^(2*n+1) * A.card := by
  obtain ⟨β,B,d,hB,hfreq⟩ := power_records A K n
  have h := count_records _ _ _ _ _ hfreq
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n+1) hA)
  refine h.trans ?_
  rw [card_product, hB]
  calc
    _ ≤ (2*K)^(n+1) * (A.card * (A.card * (K*A.card)^n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left small n)))
    _ = _ := by
      have e : 2*n+1 = n+(n+1) := by omega
      rw [e, Nat.mul_pow K A.card, Nat.mul_pow 2 K, Nat.pow_add K n (n+1),
          Nat.pow_succ A.card n]
      ring

/-- The short record for sa is (u, v⁻¹a) for a representation s = uv⁻¹. -/
theorem translate_bound (A : Finset G) (K : ℕ) (hA : 0 < A.card)
    (small : (delta A).card ≤ K * A.card) :
    (times (popular A K) A).card ≤ 2 * K^2 * A.card := by
  have high (x : G) (hx : x ∈ times (popular A K) A) :
      A.card ≤ 2*K * freq (A ×ˢ delta A) (readRecord id) x := by
    obtain ⟨s,hs,a,ha,rfl⟩ := mem_times.mp hx
    apply Nat.le_trans (mem_filter.mp hs).2 (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun p : G × G => (p.1, p.2⁻¹ * a))
    · rintro ⟨u,v⟩ h
      obtain ⟨h,e⟩ := mem_filter.mp h
      obtain ⟨hu,hv⟩ := mem_product.mp h
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_image.mpr
        ⟨(v,a),mem_product.mpr ⟨hv,ha⟩,rfl⟩⟩,?_⟩
      rw [← e]
      exact (mul_assoc u v⁻¹ a).symm
    · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ h
      change (u, v⁻¹ * a) = (u', v'⁻¹ * a) at h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (inv_injective (mul_right_cancel h.2))
  apply Nat.le_of_mul_le_mul_right _ hA
  refine (count_records _ _ _ _ _ high).trans ?_
  rw [card_product]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)).trans_eq (by ring)


/-- The covering set is itself symmetric, contains the identity and lies
in R³, as required by the approximate group input. -/
structure IsApproximateGroup (R : Finset G) (k : ℕ) : Prop where
  one_mem : 1 ∈ R
  inv_mem : ∀ r ∈ R, r⁻¹ ∈ R
  cover : ∃ Y ⊆ power R 3, 1 ∈ Y ∧ (∀ y ∈ Y, y⁻¹ ∈ Y) ∧
    Y.card ≤ k ∧ times R R ⊆ times Y R

private theorem cover_bound (x s L m H : ℕ) (hs : 0 < s)
    (hc : x * s ≤ L * m) (hm : m ≤ H * s) : x ≤ L * H := by
  apply Nat.le_of_mul_le_mul_right _ hs
  rw [Nat.mul_assoc L]
  exact hc.trans (Nat.mul_le_mul_left L hm)

private theorem power_two (S : Finset G) : power S 2 = times S S := by
  rw [power, power_one]

private theorem square_one {R : Finset G} (h : (1 : G) ∈ R) : (1 : G) ∈ times R R :=
  mem_times.mpr ⟨1,h,1,h,one_mul _⟩

private theorem square_inv {R : Finset G} (h : ∀ r ∈ R, r⁻¹ ∈ R) :
    ∀ z ∈ times R R, z⁻¹ ∈ times R R := by
  intro z hz
  obtain ⟨r,hr,t,ht,rfl⟩ := mem_times.mp hz
  exact mem_times.mpr ⟨t⁻¹,h t ht,r⁻¹,h r hr,(mul_inv_rev _ _).symm⟩

/-- A cover by ZR with Z ⊆ R² can be symmetrized at cost 2|Z|+1.
This works for any symmetric R containing the identity. -/
theorem approximate_of_cover (R Z : Finset G) (k : ℕ) (he : 1 ∈ R)
    (hs : ∀ r ∈ R, r⁻¹ ∈ R) (hz : Z ⊆ times R R) (hk : 2*Z.card+1 ≤ k)
    (hc : times R R ⊆ times Z R) : IsApproximateGroup R k := by
  let Y := insert (1 : G) (Z ∪ Z.image Inv.inv)
  have contains (z : G) (h : z ∈ Z) : z ∈ Y :=
    mem_insert_of_mem (mem_union_left _ h)
  refine ⟨he,hs,Y,?_,mem_insert_self _ _,?_,?_,?_⟩
  · intro y hy
    have hy2 : y ∈ times R R := by
      rcases mem_insert.mp hy with rfl|h
      · exact square_one he
      rcases mem_union.mp h with h|h
      · exact hz h
      obtain ⟨z,hz',rfl⟩ := mem_image.mp h
      exact square_inv hs z (hz hz')
    change y ∈ times R (power R 2)
    rw [power_two]
    exact mem_times.mpr ⟨1,he,y,hy2,one_mul _⟩
  · intro y hy
    rcases mem_insert.mp hy with rfl|h
    · rw [inv_one]; exact mem_insert_self _ _
    rcases mem_union.mp h with h|h
    · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h))
    obtain ⟨z,hz',rfl⟩ := mem_image.mp h
    rw [inv_inv]
    exact contains z hz'
  · apply Nat.le_trans (card_insert_le _ _)
    apply Nat.le_trans (Nat.add_le_add_right (card_union_le Z (Z.image Inv.inv)) 1)
    have h : (Z.image Inv.inv).card ≤ Z.card := card_image_le
    omega
  · intro x hx
    obtain ⟨z,hz',r,hr,rfl⟩ := mem_times.mp (hc hx)
    exact mem_times.mpr ⟨z,contains z hz',r,hr,rfl⟩

/-- The exact approximate-group input needed by the structure theorem.
R is specified by A and K alone. In particular no auxiliary covering
hypotheses or constants occur on the input side. -/
theorem from_small_doubling (A : Finset G) (K : ℕ) (hA : 0 < A.card) (hK : 0 < K)
    (small : (delta A).card ≤ K * A.card) :
    let R := power (popular A K) 2
    IsApproximateGroup R (129*K^10) ∧ (power R 4).card ≤ 256*K^15*A.card ∧
      ∃ X ⊆ A, X.card ≤ 4*K^3 ∧ A ⊆ times R X := by
  let S := popular A K
  let R := power S 2
  have he : 1 ∈ S := one_mem_popular A K hA hK
  have hn : S.Nonempty := ⟨1,he⟩
  have hs : ∀ s ∈ S, s⁻¹ ∈ S := fun _ h => inv_mem_popular A K h
  have hl := popular_lower A K hA small
  have hp := power_bound A K 7 hA small
  have hR2 : times R R = power S 4 := (power_add S 2 2).symm
  have hR : R = times S S := power_two S
  refine ⟨?_,?_,?_⟩
  · obtain ⟨Z,hz,hc,ho⟩ := cover_left_symmetric (power S 4) S hn hs
    have h5 : times (power S 4) S = power S 5 := by
      simpa only [power_one] using (power_add S 4 1).symm
    rw [h5] at hc
    have hZ : Z.card ≤ 64*K^10 := by
      have p := power_bound A K 4 hA small
      exact (cover_bound _ _ _ _ _ (card_pos.mpr hn) (hc.trans p) hl).trans_eq (by ring)
    apply approximate_of_cover R Z
    · rw [hR]; exact square_one he
    · rw [hR]; exact square_inv hs
    · rw [hR2]; exact hz
    · have hpos : 0 < K^10 := Nat.pow_pos hK
      omega
    · rw [hR2, hR]; exact ho
  · rw [power_mul]; exact hp
  · obtain ⟨X,hx,hc,ho⟩ := cover_right_symmetric A S hn hs
    refine ⟨X,hx,?_,?_⟩
    · exact (cover_bound _ _ _ _ _ (card_pos.mpr hn)
        (hc.trans (translate_bound A K hA small)) hl).trans_eq (by ring)
    · rw [power_two]; exact ho


/-- Any cover by right translates Pz gives a partition whose representatives
belong to A. A point and its representative have right difference in PP⁻¹.
Idempotence ensures that each representative belongs to its own block. -/
theorem partition_of_right_cover (A P Z : Finset G) (hc : A ⊆ times P Z) :
    ∃ r : ↥A → ↥A, (∀ a, r (r a) = r a) ∧
      (univ.image r).card ≤ Z.card ∧
      ∀ a, a.val * (r a).val⁻¹ ∈ times P (P.image Inv.inv) := by
  classical
  have pick (a : ↥A) : ∃ z : G, z ∈ Z ∧ ∃ p ∈ P, p*z = a.val := by
    obtain ⟨p,hp,z,hz,e⟩ := mem_times.mp (hc a.property)
    exact ⟨z,hz,p,hp,e⟩
  let z (a : ↥A) := Classical.choose (pick a)
  have hz (a : ↥A) : z a ∈ Z ∧ ∃ p ∈ P, p*z a = a.val :=
    Classical.choose_spec (pick a)
  let U := univ.image z
  have hu : U ⊆ Z := by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact (hz a).1
  have rep (t : ↥U) : ∃ a : ↥A, z a = t.val := by
    obtain ⟨a,_,e⟩ := mem_image.mp t.property
    exact ⟨a,e⟩
  let b (t : ↥U) := Classical.choose (rep t)
  let label (a : ↥A) : ↥U := ⟨z a,mem_image_of_mem z (mem_univ _)⟩
  have same (a : ↥A) : z (b (label a)) = z a :=
    Classical.choose_spec (rep (label a))
  refine ⟨fun a => b (label a),?_,?_,?_⟩
  · intro a
    exact congrArg b (Subtype.ext (same a))
  · calc
      _ ≤ (univ.image b).card := by
        apply card_le_card
        intro v hv
        obtain ⟨a,_,rfl⟩ := mem_image.mp hv
        exact mem_image_of_mem b (mem_univ _)
      _ ≤ (univ : Finset ↥U).card := card_image_le
      _ = U.card := by simp
      _ ≤ Z.card := card_le_card hu
  · intro a
    obtain ⟨p,hp,e⟩ := (hz a).2
    obtain ⟨q,hq,e'⟩ := (hz (b (label a))).2
    rw [same a] at e'
    refine mem_times.mpr ⟨p,hp,q⁻¹,mem_image_of_mem _ hq,?_⟩
    change p * q⁻¹ = a.val * (b (label a)).val⁻¹
    rw [← e, ← e', mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-- Passage from the structural input R ⊆ WP to the partition used in the
joint counting argument. No normalizer or commutativity assumption is made. -/
theorem partition_from_structure (A : Finset G) (K : ℕ)
    (hA : 0 < A.card) (hK : 0 < K) (small : (delta A).card ≤ K * A.card)
    (W P : Finset G) (hsym : ∀ p ∈ P, p⁻¹ ∈ P)
    (hl : power (popular A K) 2 ⊆ times W P)
    (hp : P ⊆ power (power (popular A K) 2) 4) :
    P.card ≤ 256*K^15*A.card ∧ (times P (P.image Inv.inv)).card ≤ P.card^2 ∧
    ∃ r : ↥A → ↥A, (∀ a, r (r a) = r a) ∧
      (univ.image r).card ≤ 4*K^3*W.card ∧
      ∀ a, a.val * (r a).val⁻¹ ∈ times P (P.image Inv.inv) := by
  obtain ⟨hR,hsize,X,_,hx,hc⟩ := from_small_doubling A K hA hK small
  have bound (B C : Finset G) : (times B C).card ≤ B.card * C.card := by
    unfold times
    exact card_image_le.trans_eq (card_product _ _)
  refine ⟨(card_le_card hp).trans hsize,?_,?_⟩
  · rw [pow_two]
    exact (bound P _).trans (Nat.mul_le_mul_left _ card_image_le)
  let Z := times (W.image Inv.inv) X
  have hz : Z.card ≤ 4*K^3*W.card := by
    rw [Nat.mul_comm (4*K^3)]
    exact (bound _ _).trans (Nat.mul_le_mul card_image_le hx)
  have hc' : A ⊆ times P Z := by
    intro a ha
    obtain ⟨r,hr,x,hx',rfl⟩ := mem_times.mp (hc ha)
    obtain ⟨w,hw,p,hp',e⟩ := mem_times.mp (hl (hR.inv_mem r hr))
    refine mem_times.mpr ⟨p⁻¹,hsym _ hp',w⁻¹*x,
      mem_times.mpr ⟨w⁻¹,mem_image_of_mem _ hw,x,hx',rfl⟩,?_⟩
    rw [← mul_assoc, ← mul_inv_rev, e, inv_inv]
  obtain ⟨r,hi,hr,he⟩ := partition_of_right_cover A P Z hc'
  exact ⟨r,hi,hr.trans hz,he⟩

end Ramsey.Growth
