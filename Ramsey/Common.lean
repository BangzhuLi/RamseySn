module

public import Ramsey.Assembly
public import Ramsey.Tails
public import Ramsey.Balancing

@[expose] public section

namespace Ramsey.Common
open Finset Ramsey.Transfer Ramsey.Budget Ramsey.Frequencies Ramsey.Merging
open scoped Classical
noncomputable section

variable {n m j B cutoff : ℕ} {p : Parameters}

def fibre (A : Finset (Sym n)) (x y : Fin n) := A.filter fun g => g x = y

structure Good (p : Parameters) (n m j B cutoff : ℕ) : Prop where
  slack : Slack p n j m (ell n)
  sn : 0 < p.s
  sb : p.s ≤ B
  jb : j ≤ B
  br : B = 2^p.r
  tb : p.τ ≤ B
  rt : p.r ≤ p.τ
  tlarge : 16 ≤ p.τ
  width : p.ν = p.τ
  size : n < 2^p.τ
  mass : m < 2^(4*p.τ)
  pos : 0 < cutoff
  cut : m ≤ cutoff * B^7
  rate : p.u = B^12
  cap : p.d = 10*j*p.u
  sample : p.u ≤ m
  blocks : p.q = B^4
  large : 100*p.τ*m ≤ p.U*p.u
  bands : p.bands = 8*p.r

structure Enough (p : Parameters) (m cutoff : ℕ) (A : Finset (Sym n))
    (a : Fin p.s → Sym n) (piece : Sym n → Fin p.s) (block : Fin n → Fin p.q)
    (g : Fin p.d → Sym n) : Prop where
  cut : ∀ x y, cutoff ≤ (fibre A x y).card →
    ∀ J : Finset (Fin p.s), (part (fibre A x y) piece J).Nonempty →
    2 * (part (fibre A x y) piece J).card ≤ (fibre A x y).card →
    p.u * (fibre A x y).card ≤ 4*m *
      #{k | cutDifference (fibre A x y) piece J (g k)}
  majority : ∀ x y, cutoff ≤ (fibre A x y).card →
    ∀ J : Finset (Fin p.s), (fibre A x y).card < 2 * (part (fibre A x y) piece J).card →
    ∀ i, p.u * (fibre A x y).card ≤ 4*m *
      #{k | a i * g k ∈ part (fibre A x y) piece J}
  light : ∀ b y, p.U ≤ low A block cutoff b y → ∀ i,
    p.u * low A block cutoff b y ≤ 2*m *
      #{k | a i * g k ∈ A ∧ block ((a i * g k)⁻¹ y) = b}

structure Tables (n : ℕ) (p : Parameters) where
  block : Fin n → Fin p.q
  row : Fin p.s → Fin p.d → Fin p.s → Sym n → Prop
  present : Fin p.d → Fin p.s → Fin p.s → Prop
  left : Fin p.d → Fin p.s → Fin p.s → Sym n
  right : Fin p.d → Fin p.s → Fin p.s → Sym n

structure Input (n m cutoff : ℕ) (p : Parameters) (T : Tables n p)
    (a : Fin p.s → Sym n) where
  A : Finset (Sym n)
  card : A.card = m
  piece : Sym n → Fin p.s
  delta : Sym n → Sym n
  g : Fin p.d → Sym n
  bal : ∀ b y, low A T.block cutoff b y ≤ p.z
  samp : Enough p m cutoff A a piece T.block g
  offset : ∀ b ∈ A, delta b * a (piece b) = b
  valid : Decoder.RowValid T.row a g
  row : ∀ i k, a i * g k ∈ A → T.row i k (piece (a i * g k)) (delta (a i * g k))
  rowuniq : ∀ i k j d j' d', T.row i k j d → T.row i k j' d' → j = j' ∧ d = d'
  pair : ∀ k i l, T.present k i l →
    (T.left k i l * a i)⁻¹ * (T.right k i l * a l) = g k
  edge : ∀ b ∈ A, ∀ c ∈ A, ∀ k, g k = b⁻¹ * c → T.present k (piece b) (piece c)

end
end Ramsey.Common
