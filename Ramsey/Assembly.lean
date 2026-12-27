module

public import Ramsey.Transport
public import Ramsey.Frequencies
public import Ramsey.Budget

@[expose] public section

/-!
# Assembly using the actual frequency channels

For any family of header and literal streams satisfying the stated finite
conditions, derive the exact adaptive cover, sum the charges with the
two different key spaces, reindex the channels, and build a stream
profile. Header production and the source of the local stream witnesses
are explicit inputs to this construction.
-/

namespace Ramsey.Assembly
open Finset Ramsey.Transfer Ramsey.Transport Ramsey.Frequencies Ramsey.Budget
open scoped Classical
noncomputable section

/-- The actual channels, indexed with a common high threshold count `m`. -/
abbrev Index (n m : ℕ) (p : Parameters) := Message (Fin n) (Fin p.q) m p.z

variable {n m j ℓ : ℕ}

/-- Selection at a common count, which will be identified with the cardinality
of each witness set separately. -/
def pick (p : Parameters) (A : Finset (Sym n)) (block : Fin n → Fin p.q)
    (u₀ m : ℕ) : Index n m p → Finset (Fin n)
  | .inl (x, t) => {y | t.val < high A u₀ x y}
  | .inr (b, t) => {y | t.val < low A block u₀ b y}

/-- Number of direct literal bits below the low cutoff in one block. -/
def tailBits (p : Parameters) (A : Finset (Sym n)) (block : Fin n → Fin p.q)
    (u₀ m : ℕ) (b : Fin p.q) : ℕ :=
  ∑ t : Fin p.z, #{y | y ∈ pick p A block u₀ m (.inr (b, t)) ∧
    low A block u₀ b y < p.U} * p.s * p.ν

theorem exposure (p : Parameters) (A : Finset (Sym n)) (block : Fin n → Fin p.q)
    (u₀ : ℕ) (hm : A.card = m)
    (hb : ∀ b y, low A block u₀ b y ≤ p.z) :
    (∀ y, #{a | y ∈ pick p A block u₀ m a} = m) ∧
    (∑ a, (pick p A block u₀ m a).card) = n * m ∧
    (∑ b, tailBits p A block u₀ m b) ≤ p.q * n * p.U * p.s * p.ν := by
  subst m
  have he : pick p A block u₀ A.card = selected A block u₀ p.z := by
    funext a
    cases a with
    | inl v => cases v; rfl
    | inr v => cases v; rfl
  unfold tailBits
  rw [he]
  refine ⟨exact_cover A block u₀ p.z hb, ?_, ?_⟩
  · simpa using total_occurrences A block u₀ p.z hb
  · simpa using tail_cost A block u₀ p.z p.U p.s p.ν

/-- The scalar bound for a family of independently reset dictionaries.
Use capacity one for each high input and block cardinality for low inputs. -/
theorem fresh_sum {J : Type*} [Fintype J] (p : Parameters)
    (amount capacity : J → ℕ) (t : ℕ)
    (hcap : ∑ b, capacity b = n)
    (h : ∀ b, p.u * amount b ≤ t * m * (p.d * capacity b)) :
    p.u * ((∑ b, amount b) * p.ν) ≤ t * n * p.d * p.ν * m := by
  calc
    _ = (∑ b, p.u * amount b) * p.ν := by rw [← mul_sum, mul_assoc]
    _ ≤ (∑ b, t * m * (p.d * capacity b)) * p.ν :=
      Nat.mul_le_mul_right _ (sum_le_sum fun b _ => h b)
    _ = _ := by rw [← mul_sum, ← mul_sum, hcap]; ring

/-- Data for a class of centre tuples with common public information.
The header pays for selections, weights, graph identifiers, seeds, and low
block images. The two literal hypotheses are in the units of the decoder
theorems, with no division or rounding by the sampling rate. -/
structure Packet (n m j ℓ : ℕ) where
  p : Parameters
  slack : Slack p n j m ℓ
  width_pos : 0 < p.ν
  capacity : n ≤ 2 ^ p.ν
  dict : Finset (Sym n)
  small : p.s * dict.card ≤ n ^ 5
  count : ℕ
  centre : Fin count → Fin p.s → Sym n
  unique : Function.Injective centre
  A : Fin count → Finset (Sym n)
  size : ∀ x, (A x).card = m
  block : Fin n → Fin p.q
  cutoff : ℕ
  balance : ∀ x b y, low (A x) block cutoff b y ≤ p.z
  msg : Index n m p → Channel centre
  sets : ∀ x a, (msg a).selected x = pick p (A x) block cutoff m a
  headers : ∀ x, (∑ a, ((msg a).header x).length) ≤
    Fintype.card (Index n m p) * p.τ + (∑ a, ((msg a).selected x).card) * (p.τ + 4 * p.τ) +
    2 * n * p.bands * graphUnit j m p.r + n * m * (32 * p.r) + n * p.z * p.s * p.ν
  highBound : ∀ x i, p.u * (∑ t, ((msg (.inl (i, t))).literals x).length) ≤ 4 * m * p.d
  fresh : Fin count → Fin p.q → ℕ
  lowBound : ∀ x b, p.u * fresh x b ≤ 2 * m * (p.d * #{i | block i = b})
  lowSplit : ∀ x b, (∑ t, ((msg (.inr (b, t))).literals x).length) * p.ν ≤
    fresh x b * p.ν + tailBits p (A x) block cutoff m b

namespace Packet
variable (P : Packet n m j ℓ)

def charges (x : Fin P.count) : Charges where
  header := Fintype.card (Index n m P.p) * P.p.τ +
    (∑ a, ((P.msg a).selected x).card) * (P.p.τ + 4 * P.p.τ)
  graphs := 2 * n * P.p.bands * graphUnit j m P.p.r
  seeds := n * m * (32 * P.p.r)
  freshHigh := (∑ i, ∑ t, ((P.msg (.inl (i, t))).literals x).length) * P.p.ν
  freshLow := (∑ b, P.fresh x b) * P.p.ν
  images := n * P.p.z * P.p.s * P.p.ν
  tail := ∑ b, tailBits P.p (P.A x) P.block P.cutoff m b

theorem within (x : Fin P.count) : Within (P.charges x) P.p n j m := by
  obtain ⟨_, ho, ht⟩ := exposure P.p (P.A x) P.block P.cutoff (P.size x) (P.balance x)
  refine ⟨?_, le_rfl, le_rfl, ?_, ?_, le_rfl, ht⟩
  · have hc : Fintype.card (Index n m P.p) ≤ (n + 2) * m := by
      have hh : Fintype.card (Fin P.p.q) * P.p.z ≤ 2 * m := by
        rw [Fintype.card_fin, mul_comm]
        exact P.slack.hz
      simpa using message_count (X := Fin n) (S := Fin P.p.q) m P.p.z hh
    simp only [charges, P.sets x, ho]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _
  · apply fresh_sum (J := Fin n) P.p
      (fun i => ∑ t, ((P.msg (.inl (i, t))).literals x).length) (fun _ => 1) 4
    · simp
    · intro i
      simpa using P.highBound x i
  · apply fresh_sum P.p (P.fresh x) (fun b => #{i | P.block i = b}) 2 _ (P.lowBound x)
    simpa using sum_card_fiberwise_eq_card_filter univ univ P.block

theorem charge_actual (x : Fin P.count) :
    (∑ a, (((P.msg a).header x).length + P.p.ν * ((P.msg a).literals x).length)) ≤
      (P.charges x).total := by
  have hlo := sum_le_sum (s := univ) (fun b _ => P.lowSplit x b)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul] at hlo
  rw [sum_add_distrib, ← mul_sum, Fintype.sum_sum_type
    (fun i => ((P.msg i).literals x).length), Fintype.sum_prod_type,
    Fintype.sum_prod_type, mul_comm, add_mul]
  have hh := P.headers x
  simp only [Charges.total, charges]
  omega

theorem exact (x : Fin P.count) (y : Fin n) : #{a | y ∈ (P.msg a).selected x} = m := by
  simp only [P.sets x]
  exact (exposure P.p (P.A x) P.block P.cutoff (P.size x) (P.balance x)).1 y

/-- Entry point from concrete frequency channels to the finite profile. -/
def toStream : StreamProfile n m (1516344 * j * ℓ) where
  rows := P.p.s
  dict := P.dict
  small := P.small
  count := P.count
  centre := P.centre
  unique := P.unique
  channels := Fintype.card (Index n m P.p)
  message := fun i => P.msg ((Fintype.equivFin _).symm i)
  covers := by
    intro x y
    have h := P.exact x y
    rw [card_filter] at h ⊢
    exact ((Fintype.equivFin (Index n m P.p)).symm.sum_comp
      (fun a => if y ∈ (P.msg a).selected x then 1 else 0)).trans h |>.ge
  width := P.p.ν
  positive := P.width_pos
  enough := P.capacity
  budget := by
    intro x
    have h := (P.charge_actual x).trans (local_cost P.slack (P.within x))
    exact le_trans ((Fintype.equivFin (Index n m P.p)).symm.sum_comp
      (fun a => ((P.msg a).header x).length + P.p.ν * ((P.msg a).literals x).length)).le h

theorem count_le (hm : 0 < m) : P.count ≤ 2 ^ (1516344 * j * ℓ) :=
  P.toStream.count_le hm

end Packet
end
end Ramsey.Assembly
