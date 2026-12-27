module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section
/-! BGT, The structure of approximate groups (2012).
The topology is discrete. Every subset is open. Products are graphs of
partial functions. No associativity or cancellation outside their domains. -/
namespace BGT

structure Local (G : Type) where
  e : G
  inv : G → G
  mul : G → G → G → Prop
  unique : ∀ {a b x y}, mul a b x → mul a b y → x = y
  assoc : ∀ {a b c ab bc x y}, mul a b ab → mul b c bc →
    mul ab c x → mul a bc y → x = y
  left : ∀ a, mul e a a
  right : ∀ a, mul a e a
  leftInv : ∀ a, mul (inv a) a e
  rightInv : ∀ a, mul a (inv a) e

namespace Local
variable {G : Type} (L : Local G)

/-- B.4. Assign a value to every contiguous subword. Repeated identical
subwords have the same value by uniqueness of binary products. -/
def Product (w : List G) (z : G) : Prop :=
  ∃ v : List G → G, v [] = L.e ∧ (∀ x, v [x] = x) ∧ v w = z ∧
    ∀ a b c d : List G, a ++ b ++ c ++ d = w → L.mul (v b) (v c) (v (b ++ c))

def Words (A : Set G) (n : ℕ) (w : List G) : Prop :=
  w.length = n ∧ ∀ x ∈ w, x ∈ A

def Domain (A : Set G) (n : ℕ) : Prop :=
  ∀ w, Words A n w → ∃ z, L.Product w z

def power (A : Set G) (n : ℕ) : Set G :=
  {z | ∃ w, Words A n w ∧ L.Product w z}

def pair (A B : Set G) : Set G :=
  {z | ∃ a ∈ A, ∃ b ∈ B, L.mul a b z}

def Symmetric (A : Set G) : Prop := L.e ∈ A ∧ ∀ a ∈ A, L.inv a ∈ A

/-- 1.1–1.2. Symmetry makes the domain on A ∪ A⁻¹ the domain on A. -/
def Approximate (K : ℝ) (A : Finset G) : Prop :=
  L.Symmetric A ∧ L.Domain A 200 ∧
  ∃ X : Finset G, L.Symmetric X ∧ (X : Set G) ⊆ L.power A 3 ∧
    (X.card : ℝ) ≤ K ∧ L.pair A A ⊆ L.pair X A

/-- B.7 in the restriction to V. -/
def Cancellative (V : Set G) : Prop :=
  (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ V, L.mul a b z → L.mul a c z → b = c) ∧
  (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ z ∈ V, L.mul b a z → L.mul c a z → b = c) ∧
  (∀ a ∈ V, ∀ b ∈ V, ∀ x ∈ V, ∀ y ∈ V, L.mul a b x →
    L.mul (L.inv b) (L.inv a) y → L.inv x = y)

def Subgroup (H : Set G) : Prop :=
  L.Symmetric H ∧ ∀ a ∈ H, ∀ b ∈ H, ∃ z ∈ H, L.mul a b z

/-- 2.9, B.11–12. W is saturated on both sides. The product graph
below specifies exactly when representatives can multiply inside W. -/
structure QuotientData (Q : Type) where
  H : Finset G
  V : Set G
  W : Set G
  groupH : L.Subgroup H
  inW : (H : Set G) ⊆ W
  inV : W ⊆ V
  symV : L.Symmetric V
  symW : L.Symmetric W
  cancel : L.Cancellative V
  normal : ∀ a ∈ V, ∀ h ∈ H, ∀ z ∈ V,
    L.Product [a,h,L.inv a] z → z ∈ H
  six : L.Domain W 6 ∧ L.power W 6 ⊆ V
  saturated : L.pair W H = W ∧ L.pair H W = W
  quotient : Local Q
  qcancel : quotient.Cancellative Set.univ
  π : G → Q
  onto : ∀ q, ∃ x ∈ W, π x = q
  identity : π L.e = quotient.e
  inverse : ∀ x ∈ W, π (L.inv x) = quotient.inv (π x)
  fibers : ∀ x ∈ W, ∀ y ∈ W, π x = π y ↔ ∃ z ∈ H, L.mul x (L.inv y) z
  graph : ∀ a b c, quotient.mul a b c ↔
    ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, π x = a ∧ π y = b ∧ π z = c ∧ L.mul x y z

abbrev Letter (r : ℕ) := Fin r × Bool
abbrev Word (r : ℕ) := List (Letter r)
variable {r : ℕ}

def readLetter (u : Fin r → G) (a : Letter r) : G :=
  if a.2 then u a.1 else L.inv (u a.1)

/-- 2.3 counts occurrences of both signs together, by formal index. -/
def Fits (N : Fin r → ℝ) (w : Word r) : Prop :=
  ∀ i, ((w.filter (fun a => a.1 == i)).length : ℝ) ≤ N i

def Box (u : Fin r → G) (N : Fin r → ℝ) (P : Set G) : Prop :=
  (∀ w, Fits N w → ∃ z, L.Product (w.map (L.readLetter u)) z) ∧
  ∀ z, z ∈ P ↔ ∃ w, Fits N w ∧ L.Product (w.map (L.readLetter u)) z

def reverseSigns (w : Word r) : Word r := w.reverse.map fun a => (a.1,!a.2)
def bracket (v w : Word r) : Word r := reverseSigns v ++ reverseSigns w ++ v ++ w

inductive Tree : ℕ → Word r → Prop
  | leaf (a : Letter r) : Tree 1 [a]
  | node {i j v w} : Tree i v → Tree j w → Tree (i+j) (bracket v w)

def ordered (n : Fin r → ℤ) : Word r :=
  (List.finRange r).flatMap fun i => List.replicate (n i).natAbs (i,decide (0 ≤ n i))

noncomputable def volume (N : Fin r → ℝ) : ℕ :=
  ((List.finRange r).map fun i => 2 * ⌊N i⌋₊ + 1).prod

/-- Outside the tail the admissible count is zero. Inside it the
auxiliary box uses precisely C Nₖ / (Nᵢ Nⱼ), including fractions. -/
def Triangular (u : Fin r → G) (N : Fin r → ℝ) (C : ℝ) : Prop :=
  ∀ i j : Fin r, i < j → ∀ a b : Bool,
    ∃ T : Set G, L.Box u (fun k => if j < k then C * N k / (N i * N j) else 0) T ∧
      ∃ z ∈ T, L.Product ((bracket [(i,a)] [(j,b)]).map (L.readLetter u)) z

def Proper (u : Fin r → G) (N : Fin r → ℝ) (C : ℝ) : Prop :=
  ∀ n : Fin r → ℤ, (∀ i, |(n i : ℝ)| ≤ N i / C) →
    ∃ z, L.Product ((ordered n).map (L.readLetter u)) z ∧
      ∀ m : Fin r → ℤ, (∀ i, |(m i : ℝ)| ≤ N i / C) →
        L.Product ((ordered m).map (L.readLetter u)) z → m = n

/-- Definitions 2.5 and 2.6 in the quotient, including volume there. -/
def Normal (P : Finset G) (r s : ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∃ (u : Fin r → G) (N : Fin r → ℝ), (∀ i, 0 < N i) ∧
    L.Box u N P ∧
    (∀ w, Tree (s+1) w → L.Product (w.map (L.readLetter u)) L.e) ∧
    L.Triangular u N C ∧ L.Proper u N C ∧
    (volume N : ℝ) ≤ C * P.card ∧ (P.card : ℝ) ≤ C * volume N
end Local
end BGT
