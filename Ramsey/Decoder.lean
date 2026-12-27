module

public import Ramsey.Merging
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Pairwise
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Decoding shared differences

An edge is labelled by a group element acting on the left. A path from the seed
recovers a centre image. The definitions below separate public information
(edges, seed, row entries, key sets) from hidden witnesses (centres, sample
labels, and the values attached to keys).

The stream decoder reads a symbol exactly when the current key set misses
all earlier key sets. The charging result counts actual symbols over all
thresholds, with a fresh dictionary at every threshold.
-/

namespace Ramsey.Decoder

noncomputable section
open scoped Classical

section Graph

variable {G X I K : Type*} [Group G] [MulAction G X]

/-- A replacement pair can be used whenever it has the same oriented difference.
Only the original pair is required to agree at the input letter. -/
theorem substitute_pair {a b c d u v : G} {x : X}
    (h : u • x = v • x) (he : (b * a)⁻¹ * (d * c) = u⁻¹ * v) :
    c • x = (d⁻¹ * b) • (a • x) := by
  have hfix : ((b * a)⁻¹ * (d * c)) • x = x := by
    rw [he, mul_smul, ← h, inv_smul_smul]
  rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul] at hfix
  rw [mul_smul, eq_inv_smul_iff]
  exact hfix

/-- Directed entries can be traversed in either direction. -/
inductive Route (E : I → I → G → Prop) : I → I → G → Prop where
  | edge {i j t} (h : E i j t) : Route E i j t
  | stay (i) : Route E i i 1
  | back {i j t} (h : Route E i j t) : Route E j i t⁻¹
  | join {i j k t s} (h : Route E i j t) (g : Route E j k s) :
      Route E i k (s * t)

variable {E : I → I → G → Prop} {r j : I}

/-- The component computed from the transmitted edge table. -/
def Connected (E : I → I → G → Prop) : I → I → Prop :=
  Relation.EqvGen (fun i j => ∃ t, E i j t)


/-- For each transmitted label, the block pair table gives a pair of offsets
whenever its entry is present. Repeated labels may be deduplicated. -/
def edgesOf (present : K → I → I → Prop) (left right : K → I → I → G)
    (L : List K) (i j : I) (t : G) : Prop :=
  ∃ k ∈ L, present k i j ∧ t = (right k i j)⁻¹ * left k i j

/-- Projecting away the offsets gives exactly the graph used for merging. -/
theorem connected_edgesOf (present : K → I → I → Prop)
    (left right : K → I → I → G) (L : List K) (i j : I) :
    Connected (edgesOf present left right L) i j ↔
      Relation.EqvGen (fun i j => ∃ k ∈ L, present k i j) i j := by
  have h : (fun i j => ∃ t, edgesOf present left right L i j t) =
      (fun i j => ∃ k ∈ L, present k i j) := by
    funext i j
    apply propext
    constructor
    · rintro ⟨_, k, hk, he, _⟩
      exact ⟨k, hk, he⟩
    · rintro ⟨k, hk, he⟩
      exact ⟨_, k, hk, he, rfl⟩
  rw [Connected, h]

/-- A fixed-letter difference validates every entry on its table page,
including one chosen from a different fibre. -/
theorem edgesOf_valid {present : K → I → I → Prop}
    {left right : K → I → I → G} {L : List K} {x : X} {a : I → G} {g : K → G}
    (hfix : ∀ k ∈ L, g k • x = x)
    (hpair : ∀ k i j, present k i j →
      (left k i j * a i)⁻¹ * (right k i j * a j) = g k) :
    ∀ i j t, edgesOf present left right L i j t → a j • x = t • (a i • x) := by
  rintro i j _ ⟨k, hk, he, rfl⟩
  apply substitute_pair (u := 1) (v := g k)
  · rw [one_smul, hfix k hk]
  · rw [hpair k i j he, inv_one, one_mul]

theorem route_exists (h : Connected E r j) : ∃ t, Route E r j t := by
  induction h with
  | rel i k he =>
    obtain ⟨t, ht⟩ := he
    exact ⟨t, .edge ht⟩
  | refl i => exact ⟨1, .stay i⟩
  | symm i k _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t⁻¹, .back ht⟩
  | trans i k l _ _ ih ih' =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := ih'
    exact ⟨s * t, .join ht hs⟩

theorem propagate {a : I → G} {x : X}
    (hE : ∀ i k t, E i k t → a k • x = t • (a i • x))
    {t : G} (h : Route E r j t) : a j • x = t • (a r • x) := by
  induction h with
  | edge hp => exact hE _ _ _ hp
  | stay i => rw [one_smul]
  | back _ ih => rw [ih, inv_smul_smul]
  | join _ _ ih ih' => rw [ih', ih, mul_smul]

/-- The decoder fixes a route from the public edge table alone.
Off the selected component the value is immaterial. -/
def restore (E : I → I → G → Prop) (r : I) (d : G) (y : X) (j : I) : X :=
  if h : Connected E r j then (route_exists h).choose • (d⁻¹ • y) else y

theorem restore_correct {a : I → G} {x y : X} {d : G}
    (hE : ∀ i k t, E i k t → a k • x = t • (a i • x))
    (hseed : (d * a r) • x = y) (h : Connected E r j) :
    restore E r d y j = a j • x := by
  have hs : d⁻¹ • y = a r • x := by rw [← hseed, mul_smul, inv_smul_smul]
  rw [restore, dite_eq_left h, hs]
  exact (propagate hE (route_exists h).choose_spec).symm

/-- A row is specified by its nonempty entries `row i k j d`.
The actual permutation attached to index `k` stays hidden. -/
def RowValid (row : I → K → I → G → Prop) (a : I → G) (g : K → G) : Prop :=
  ∀ i k j d, row i k j d → a i * g k = d * a j

variable [Fintype K]

/-- High multiplicity, with one input letter and a seed for the component. -/
def highKeys (row : I → K → I → G → Prop)
    (E : I → I → G → Prop) (r : I) (d : G) (y : X) (i : I) : Finset K :=
  Finset.univ.filter fun k => ∃ j b, row i k j b ∧ Connected E r j ∧
    b • restore E r d y j = y

/-- Low multiplicity. The second component of a key identifies the input letter. -/
def lowKeys (row : I → K → I → G → Prop) (S : Finset X)
    (images : I → X → X) (y : X) (i : I) : Finset (K × X) :=
  (Finset.univ ×ˢ S).filter fun k => ∃ j b, row i k.1 j b ∧ b • images j k.2 = y

variable {row : I → K → I → G → Prop} {a : I → G} {g : K → G}
  {x y : X} {d : G} {i : I} {S : Finset X} {images : I → X → X}

/-- Exactness, including the converse needed to transfer the sampled key count. -/
theorem highKeys_exact
    (hE : ∀ i k t, E i k t → a k • x = t • (a i • x))
    (hseed : (d * a r) • x = y) (k : K) :
    k ∈ highKeys row E r d y i ↔
    ∃ j b, row i k j b ∧ Connected E r j ∧ (b * a j) • x = y := by
  simp only [highKeys, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, b, hr, hc, hb⟩
    exact ⟨j, b, hr, hc, by rw [mul_smul, ← restore_correct hE hseed hc, hb]⟩
  · rintro ⟨j, b, hr, hc, hb⟩
    exact ⟨j, b, hr, hc, by rw [restore_correct hE hseed hc, ← mul_smul, hb]⟩

theorem highKeys_value (hr : RowValid row a g)
    (hE : ∀ i k t, E i k t → a k • x = t • (a i • x))
    (hseed : (d * a r) • x = y) {k : K} (hk : k ∈ highKeys row E r d y i) :
    g k • x = (a i)⁻¹ • y := by
  obtain ⟨j, b, he, _, hy⟩ := (highKeys_exact hE hseed k).mp hk
  rw [eq_inv_smul_iff, ← mul_smul, hr _ _ _ _ he, hy]

theorem lowKeys_exact (hi : ∀ j, ∀ z ∈ S, images j z = a j • z) (k : K × X) :
    k ∈ lowKeys row S images y i ↔
    k.2 ∈ S ∧ ∃ j b, row i k.1 j b ∧ (b * a j) • k.2 = y := by
  simp only [lowKeys, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hz, j, b, hr, hb⟩
    exact ⟨hz, j, b, hr, by rw [mul_smul, ← hi j k.2 hz, hb]⟩
  · rintro ⟨hz, j, b, hr, hb⟩
    exact ⟨hz, j, b, hr, by rw [hi j k.2 hz, ← mul_smul, hb]⟩

theorem lowKeys_value (hr : RowValid row a g)
    (hi : ∀ j, ∀ z ∈ S, images j z = a j • z)
    {k : K × X} (hk : k ∈ lowKeys row S images y i) :
    g k.1 • k.2 = (a i)⁻¹ • y := by
  obtain ⟨_, j, b, he, hy⟩ := (lowKeys_exact hi k).mp hk
  rw [eq_inv_smul_iff, ← mul_smul, hr _ _ _ _ he, hy]

end Graph

section Stream

variable {K X : Type*}

/-- One occurrence in the fixed full order. The symbol is hidden.
The header determines the keys and the weight. -/
structure Event (K X : Type*) where
  keys : Finset K
  symbol : X
  weight : ℕ

/-- Hidden values assigned to each key agree with every occurrence.
The high case uses `fun k => g k • x` and the low case uses
`fun k => g k.1 • k.2`. -/
def Consistent (f : K → X) (xs : List (Event K X)) : Prop :=
  ∀ e ∈ xs, ∀ k ∈ e.keys, f k = e.symbol

/-- The stream of literal symbols contains no branch markers. -/
def encode (seen : Finset K) : List (Event K X) → List X
  | [] => []
  | e :: xs =>
    let rest := encode (seen ∪ e.keys) xs
    if Disjoint e.keys seen then e.symbol :: rest else rest

/-- A visible key recovers the current symbol. If none is visible, read one literal. -/
def readOne (seen : Finset K) (db : K → X) (keys : Finset K)
    (input : List X) : Option (X × List X) :=
  if h : Disjoint keys seen then
    match input with
    | [] => none
    | v :: tail => some (v, tail)
  else some (db (Finset.not_disjoint_iff.mp h).choose, input)

/-- Start with an empty `seen` and an arbitrary dictionary. Keys are determined
by the public header, with no need for a hidden key assignment. -/
def decode (seen : Finset K) (db : K → X) :
    List (Finset K) → List X → Option (List X × List X)
  | [], input => some ([], input)
  | keys :: rest, input => do
    let (v, tail) ← readOne seen db keys input
    let db' := fun k => if k ∈ keys then v else db k
    let (vs, leftover) ← decode (seen ∪ keys) db' rest tail
    return (v :: vs, leftover)

/-- Concatenated fields are parsed without ambiguity.
The trailing list may contain arbitrary further data. -/
theorem decode_encode {f db : K → X} {xs : List (Event K X)}
    (hc : Consistent f xs) {seen : Finset K} (hb : ∀ k ∈ seen, db k = f k)
    (suffix : List X) :
    decode seen db (xs.map Event.keys) (encode seen xs ++ suffix) =
      some (xs.map Event.symbol, suffix) := by
  induction xs generalizing seen db with
  | nil => rfl
  | cons e xs ih =>
    have he := hc e (.head _)
    have hxs : Consistent f xs := fun u hu => hc u (.tail _ hu)
    have hread : readOne seen db e.keys (encode seen (e :: xs) ++ suffix) =
        some (e.symbol, encode (seen ∪ e.keys) xs ++ suffix) := by
      by_cases h : Disjoint e.keys seen
      · simp [readOne, encode, h]
      · obtain ⟨hm, hs⟩ := (Finset.not_disjoint_iff.mp h).choose_spec
        simp only [readOne, dite_eq_right h, encode, ite_eq_right h, hb _ hs, he _ hm]
    let db' := fun k => if k ∈ e.keys then e.symbol else db k
    have hb' : ∀ k ∈ seen ∪ e.keys, db' k = f k := by
      intro k hk
      by_cases h : k ∈ e.keys
      · simp [db', h, he k h]
      · simp [db', h, hb k ((Finset.mem_union.mp hk).resolve_right h)]
    rw [List.map_cons, List.map_cons, decode, hread]
    change (do
      let (vs, rest) ← decode (seen ∪ e.keys) db' (xs.map Event.keys)
        (encode (seen ∪ e.keys) xs ++ suffix)
      return (e.symbol :: vs, rest)) = _
    rw [ih hxs hb']
    rfl

/-- The same public header and literal stream force the same tuple of symbols,
even if two explanations use entirely different hidden assignments. -/
theorem symbols_unique {f g : K → X} {xs ys : List (Event K X)}
    (hx : Consistent f xs) (hy : Consistent g ys)
    (hk : xs.map Event.keys = ys.map Event.keys)
    (hv : encode ∅ xs = encode ∅ ys) :
    xs.map Event.symbol = ys.map Event.symbol := by
  have h₁ := decode_encode (db := f) (seen := ∅) hx (by simp) []
  have h₂ := decode_encode (db := f) (seen := ∅) hy (by simp) []
  rw [hk, hv, h₂] at h₁
  exact (congrArg Prod.fst (Option.some.inj h₁)).symm

/-- Threshold `u` uses weights at least `u + 1`. -/
def threshold (xs : List (Event K X)) (u : ℕ) : List (Event K X) :=
  xs.filter fun e => decide (u < e.weight)

theorem threshold_consistent {f : K → X} {xs : List (Event K X)}
    (hc : Consistent f xs) (u : ℕ) : Consistent f (threshold xs u) :=
  fun e he => hc e (List.mem_filter.mp he).1

/-- Each full-order literal contributes once at every threshold where it survives.
The proof uses the weight order to rule out any new first use after filtering. -/
theorem threshold_step {e : Event K X} {xs : List (Event K X)}
    (hw : ∀ b ∈ xs, e.weight ≥ b.weight) (seen : Finset K) (u : ℕ) :
    (encode seen (threshold (e :: xs) u)).length =
      (if u < e.weight ∧ Disjoint e.keys seen then 1 else 0) +
        (encode (seen ∪ e.keys) (threshold xs u)).length := by
  by_cases h : u < e.weight
  · by_cases hd : Disjoint e.keys seen <;>
      simp [threshold, h, encode, hd, Nat.add_comm]
  · have ht : threshold xs u = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      exact fun he => h (lt_of_lt_of_le (of_decide_eq_true he) (hw b hb))
    have ht' : threshold (e :: xs) u = threshold xs u :=
      List.filter_cons_of_neg (by simp [h])
    simp [ht', ht, h, encode]

/-- Total literal count when every threshold starts with the same given dictionary. -/
def literalCount (seen : Finset K) (xs : List (Event K X)) (m : ℕ) : ℕ :=
  ∑ u ∈ Finset.range m, (encode seen (threshold xs u)).length

/-- Integer form of the charging argument. In the paper `p` is the numerator
of the sampling probability, while `c` includes its denominator and the
constant in the key lower bound. The potential counts keys already charged. -/
theorem charge {p c : ℕ} {D : Finset K} {xs : List (Event K X)}
    (hw : xs.Pairwise (fun a b => a.weight ≥ b.weight))
    (hkeys : ∀ e ∈ xs, e.keys ⊆ D ∧ p * e.weight ≤ c * e.keys.card)
    {seen : Finset K} (hs : seen ⊆ D) (m : ℕ) :
    p * literalCount seen xs m + c * seen.card ≤ c * D.card := by
  induction xs generalizing seen with
  | nil =>
    simp only [literalCount, threshold, List.filter_nil, encode, List.length_nil,
      Finset.sum_const_zero, Nat.mul_zero, Nat.zero_add]
    exact Nat.mul_le_mul_left c (Finset.card_le_card hs)
  | cons e xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hw
    obtain ⟨hd, he⟩ := hkeys e (.head _)
    have hnext := ih htail (fun b hb => hkeys b (.tail _ hb)) (Finset.union_subset hs hd)
    let paid := (Finset.range m).filter fun u => u < e.weight ∧ Disjoint e.keys seen
    have hp : literalCount seen (e :: xs) m =
        paid.card + literalCount (seen ∪ e.keys) xs m := by
      simp only [literalCount, threshold_step hhead, Finset.sum_add_distrib]
      rw [← Finset.sum_filter]
      simp [paid]
    rw [hp, Nat.mul_add]
    by_cases h : Disjoint e.keys seen
    · have hbound : paid.card ≤ e.weight := by
        have hsub : paid ⊆ Finset.range e.weight :=
          fun _ hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2.1
        simpa using Finset.card_le_card hsub
      have hnew := (Nat.mul_le_mul_left p hbound).trans he
      rw [Finset.card_union_of_disjoint h.symm, Nat.mul_add] at hnext
      omega
    · have hzero : paid.card = 0 := by simp [paid, h]
      have hsub : seen ⊆ seen ∪ e.keys := Finset.subset_union_left
      have hle := Nat.mul_le_mul_left c (Finset.card_le_card hsub)
      rw [hzero, Nat.mul_zero]
      omega

/-- Fresh dictionaries at all levels. The bound has no multiplicative
factor for the number of rows. -/
theorem charge_empty {p c : ℕ} {D : Finset K} {xs : List (Event K X)}
    (hw : xs.Pairwise (fun a b => a.weight ≥ b.weight))
    (hkeys : ∀ e ∈ xs, e.keys ⊆ D ∧ p * e.weight ≤ c * e.keys.card)
    (m : ℕ) :
    p * literalCount ∅ xs m ≤ c * D.card := by
  simpa using charge hw hkeys (Finset.empty_subset D) m

end Stream

section Binary

variable {K X R : Type*} {width : ℕ}

/-- Fixed-width binary fields exist as soon as their capacity is sufficient. -/
theorem fields_exist [Fintype X] (h : Fintype.card X ≤ 2 ^ width) :
    Nonempty (X ↪ (Fin width → Bool)) :=
  Function.Embedding.nonempty_of_card_le (by simpa using h)

/-- Concatenate the fixed-width fields with no separators. -/
def fields (pack : X ↪ (Fin width → Bool)) (xs : List X) : List Bool :=
  xs.flatMap fun x => List.ofFn (pack x)

theorem fields_length (pack : X ↪ (Fin width → Bool)) (xs : List X) :
    (fields pack xs).length = width * xs.length := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    change (List.ofFn (pack x) ++ fields pack xs).length = _
    rw [List.length_append, List.length_ofFn, ih, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem fields_prefix {pack : X ↪ (Fin width → Bool)} (hw : 0 < width)
    {xs ys : List X} (hp : List.IsPrefix (fields pack xs) (fields pack ys)) :
    List.IsPrefix xs ys := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hl := hp.length_le
      rw [fields_length, fields_length, List.length_nil, Nat.mul_zero,
        List.length_cons, Nat.mul_succ] at hl
      omega
    | cons y ys =>
      obtain ⟨tail, h⟩ := hp
      simp only [fields, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨hx, hy⟩ := List.append_inj h (by simp)
      have hxy := pack.injective (List.ofFn_injective hx)
      subst y
      obtain ⟨z, hz⟩ := ih ⟨tail, hy⟩
      exact ⟨z, congrArg (List.cons x) hz⟩

/-- A successful parse with arbitrary suffix determines the complete literal
stream and all recovered symbols from any comparable binary payload. -/
theorem payload_unique {pack : X ↪ (Fin width → Bool)} (hw : 0 < width)
    {db : K → X} {keys : List (Finset K)} {xs ys u v : List X}
    (hx : ∀ suffix, decode ∅ db keys (xs ++ suffix) = some (u, suffix))
    (hy : ∀ suffix, decode ∅ db keys (ys ++ suffix) = some (v, suffix))
    (hp : List.IsPrefix (fields pack xs) (fields pack ys)) :
    xs = ys ∧ u = v := by
  obtain ⟨z, hz⟩ := fields_prefix hw hp
  have h := hx z
  rw [hz] at h
  have h' := hy []
  rw [List.append_nil] at h'
  obtain ⟨hu, hz'⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
  rw [hz', List.append_nil] at hz
  exact ⟨hz, hu⟩

/-- Binary code for a whole record, with an arbitrary self-delimiting header.
The record alphabet identifies records with identical headers and answers.
The decoder may read the key schedule directly from the header. -/
theorem binary_records [Fintype X] (hw : 0 < width)
    (hcap : Fintype.card X ≤ 2 ^ width)
    (header : R → List Bool) (keys : R → List (Finset K))
    (literals output : R → List X) (db : K → X)
    (hh : ∀ a b, List.IsPrefix (header a) (header b) →
      header a = header b ∧ keys a = keys b)
    (hd : ∀ a suffix, decode ∅ db (keys a) (literals a ++ suffix) =
      some (output a, suffix))
    (hu : ∀ a b, header a = header b → output a = output b → a = b) :
    ∃ code : R → List Bool,
      (∀ a b, List.IsPrefix (code a) (code b) → a = b) ∧
      ∀ a, (code a).length = (header a).length + width * (literals a).length := by
  obtain ⟨pack⟩ := fields_exist hcap
  refine ⟨fun a => header a ++ fields pack (literals a), ?_, ?_⟩
  · intro a b hp
    have hh' : header a = header b ∧ keys a = keys b := by
      rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hp)
        (List.prefix_append _ _) with h | h
      · exact hh a b h
      · exact ⟨(hh b a h).1.symm, (hh b a h).2.symm⟩
    change List.IsPrefix (header a ++ fields pack (literals a))
      (header b ++ fields pack (literals b)) at hp
    rw [hh'.1, List.prefix_append_right_inj] at hp
    have ha := hd a
    rw [hh'.2] at ha
    exact hu a b hh'.1 (payload_unique hw ha (hd b) hp).2
  · intro a
    rw [List.length_append, fields_length]

end Binary

section Messages

variable {K X Q : Type*}

/-- Each threshold has a uniquely decodable stream once its public header
is available. The bound concerns the sum of the actual stream lengths.
The initial dictionary is arbitrary. -/
theorem streams {xs : List Q} {key : Q → Finset K} {wt : Q → ℕ}
    {value : Q → X} {f : K → X} {D : Finset K} {p c : ℕ}
    (hw : xs.Pairwise (fun a b => wt a ≥ wt b))
    (hc : ∀ b ∈ xs, ∀ k ∈ key b, f k = value b)
    (hr : ∀ b ∈ xs, key b ⊆ D ∧ p * wt b ≤ c * (key b).card)
    (db : K → X) (levels : ℕ) :
    ∃ literals : ℕ → List X,
      (∀ u suffix, decode ∅ db ((xs.filter fun b => decide (u < wt b)).map key)
            (literals u ++ suffix) =
          some ((xs.filter fun b => decide (u < wt b)).map value, suffix)) ∧
      p * (∑ u ∈ Finset.range levels, (literals u).length) ≤ c * D.card := by
  let pack : Q → Event K X := fun b => ⟨key b, value b, wt b⟩
  have hcons : Consistent f (xs.map pack) := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
    exact hc b hb
  refine ⟨fun u => encode ∅ (threshold (xs.map pack) u), ?_, ?_⟩
  · intro u suffix
    have h := decode_encode (db := db) (seen := ∅) (threshold_consistent hcons u)
      (by simp) suffix
    simp only [threshold, List.filter_map, List.map_map] at h
    simp only [threshold, List.filter_map]
    exact h
  · apply charge_empty (xs := xs.map pack) (D := D) _ _ levels
    · exact List.pairwise_map.mpr hw
    · intro e he
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
      exact hr b hb

end Messages

section Applications

variable {G X I K : Type*} [Group G] [MulAction G X] [Fintype K]

/-- Data available to the high-multiplicity decoder for a single request.
The same graph may be used in many requests. -/
structure High (G I X : Type*) where
  i : I
  y : X
  wt : ℕ
  edges : I → I → G → Prop
  root : I
  seed : G

/-- Data available for a low-multiplicity request above the direct-write cutoff. -/
structure Low (I X : Type*) where
  i : I
  y : X
  wt : ℕ

variable {row : I → K → I → G → Prop} {a : I → G} {g : K → G}
  {p m : ℕ}

/-- High multiplicity. Assume the seed and edge identities and a supply of
sampled labels in the chosen component. The decoder uses only the public
graph, row entries, and seed. The sampling probability is `p / m`. -/
theorem high_streams (hr : RowValid row a g) (x : X)
    (xs : List (High G I X)) (hw : xs.Pairwise (fun b c => b.wt ≥ c.wt))
    (he : ∀ b ∈ xs, ∀ i j t, b.edges i j t → a j • x = t • (a i • x))
    (hs : ∀ b ∈ xs, (b.seed * a b.root) • x = b.y)
    (hsample : ∀ b ∈ xs, ∃ W : Finset K, p * b.wt ≤ 4 * m * W.card ∧
      ∀ k ∈ W, ∃ j d, row b.i k j d ∧ Connected b.edges b.root j ∧
        (d * a j) • x = b.y)
    (levels : ℕ) :
    ∃ literals : ℕ → List X,
      (∀ u suffix, decode ∅ (fun _ => x)
            ((xs.filter fun b => decide (u < b.wt)).map fun b =>
              highKeys row b.edges b.root b.seed b.y b.i)
            (literals u ++ suffix) =
          some ((xs.filter fun b => decide (u < b.wt)).map fun b =>
            (a b.i)⁻¹ • b.y, suffix)) ∧
      p * (∑ u ∈ Finset.range levels, (literals u).length) ≤
        4 * m * Fintype.card K := by
  rw [← Finset.card_univ]
  refine streams (xs := xs) (f := fun k => g k • x) (wt := High.wt)
    (key := fun b => highKeys row b.edges b.root b.seed b.y b.i)
    (value := fun b => (a b.i)⁻¹ • b.y) hw ?_ ?_ (fun _ => x) levels
  · intro b hb k hk
    exact highKeys_value hr (he b hb) (hs b hb) hk
  · intro b hb
    obtain ⟨W, hp, hW⟩ := hsample b hb
    refine ⟨Finset.subset_univ _, hp.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
    exact fun k hk => (highKeys_exact (he b hb) (hs b hb) k).mpr (hW k hk)

/-- Low multiplicity. Distinct sampled labels give distinct keys even though the
required input letter depends on the label. The ambient dictionary is restricted
to the current block. -/
theorem low_streams (hr : RowValid row a g)
    (S : Finset X) (images : I → X → X)
    (hi : ∀ j, ∀ z ∈ S, images j z = a j • z)
    (xs : List (Low I X)) (hw : xs.Pairwise (fun b c => b.wt ≥ c.wt))
    (hsample : ∀ b ∈ xs, ∃ W : Finset K, p * b.wt ≤ 2 * m * W.card ∧
      ∀ k ∈ W, ∃ z ∈ S, ∃ j d, row b.i k j d ∧ (d * a j) • z = b.y)
    (levels : ℕ) :
    ∃ literals : ℕ → List X,
      (∀ u suffix, decode ∅ Prod.snd
            ((xs.filter fun b => decide (u < b.wt)).map fun b =>
              lowKeys row S images b.y b.i)
            (literals u ++ suffix) =
          some ((xs.filter fun b => decide (u < b.wt)).map fun b =>
            (a b.i)⁻¹ • b.y, suffix)) ∧
      p * (∑ u ∈ Finset.range levels, (literals u).length) ≤
        2 * m * (Fintype.card K * S.card) := by
  rw [← Finset.card_univ, ← Finset.card_product]
  refine streams (xs := xs) (f := fun k : K × X => g k.1 • k.2) (wt := Low.wt)
    (key := fun b => lowKeys row S images b.y b.i)
    (value := fun b => (a b.i)⁻¹ • b.y) hw ?_ ?_ Prod.snd levels
  · intro b hb k hk
    exact lowKeys_value hr hi hk
  · intro b hb
    obtain ⟨W, hp, hW⟩ := hsample b hb
    refine ⟨Finset.filter_subset _ _, hp.trans (Nat.mul_le_mul_left _ ?_)⟩
    apply Finset.card_le_card_of_injOn (fun k => (k, (a b.i * g k)⁻¹ • b.y))
    · intro k hk
      obtain ⟨z, hz, j, d, hd, hy⟩ := hW k hk
      have hz' : (a b.i * g k)⁻¹ • b.y = z := by
        rw [hr _ _ _ _ hd, ← hy, inv_smul_smul]
      apply (lowKeys_exact hi _).mpr
      simp only [hz']
      exact ⟨hz, j, d, hd, hy⟩
    · exact fun _ _ _ _ he => congrArg Prod.fst he

end Applications

section FromSampling

open Ramsey.Merging

variable {I K G X Y : Type*} [Group G] [MulAction G X] [Fintype K]
  {row : I → K → I → G → Prop} {a : I → G} {g : K → G} {p m : ℕ}

section HighCase
variable [Fintype I]

/-- Sampling labels from every strict majority gives one seed plus all the
row-wise key supplies. The component can be identified by the seed, even
though its original representative is unknown to the decoder. -/
theorem seed_and_supply (seedRow : I) (x y : X) (F : Finset G) (block : G → I)
    (delta : G → G) (present : K → I → I → Prop) (left right : K → I → I → G)
    (L : List K) (hp : 0 < p) (hf : ∀ b ∈ F, b • x = y)
    (hd : ∀ b ∈ F, delta b * a (block b) = b)
    (hrow : ∀ i k, a i * g k ∈ F → row i k (block (a i * g k)) (delta (a i * g k)))
    (hsol : Solved present F block L)
    (hsample : ∀ J : Finset I, F.card < 2 * (part F block J).card →
      ∀ i, p * F.card ≤ 4 * m *
        ((Finset.univ : Finset K).filter fun k => a i * g k ∈ part F block J).card) :
    ∃ s : K × I × G, row seedRow s.1 s.2.1 s.2.2 ∧
      (s.2.2 * a s.2.1) • x = y ∧
      ∀ i, ∃ W : Finset K, p * F.card ≤ 4 * m * W.card ∧
        ∀ k ∈ W, ∃ j d, row i k j d ∧
          Connected (edgesOf present left right L) s.2.1 j ∧ (d * a j) • x = y := by
  obtain ⟨j, hj⟩ := hsol
  let J := component present L j
  let W := fun i => (Finset.univ : Finset K).filter fun k => a i * g k ∈ part F block J
  have hW : ∀ i, p * F.card ≤ 4 * m * (W i).card := hsample J hj
  have hF : 0 < F.card := by
    by_contra! h
    have hb : (part F block J).card ≤ F.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    change F.card < 2 * (part F block J).card at hj
    omega
  have hw : 0 < (W seedRow).card := by
    have h := (Nat.mul_pos hp hF).trans_le (hW seedRow)
    exact Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at h; exact lt_irrefl 0 h)
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hw
  obtain ⟨hb, hbJ⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hk).2
  have heq : J = component present L (block (a seedRow * g k)) :=
    (component_eq present L j _).mpr hbJ
  refine ⟨⟨k, block (a seedRow * g k), delta (a seedRow * g k)⟩,
    hrow _ _ hb, ?_, ?_⟩
  · exact (congrArg (fun t => t • x) (hd _ hb)).trans (hf _ hb)
  · intro i
    refine ⟨W i, hW i, ?_⟩
    intro k' hk'
    obtain ⟨hc, hcJ⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hk').2
    refine ⟨_, _, hrow _ _ hc, ?_, ?_⟩
    · apply (connected_edgesOf _ _ _ _ _ _).mpr
      apply (mem_component _ _ _ _).mp
      exact heq ▸ hcJ
    · exact (congrArg (fun t => t • x) (hd _ hc)).trans (hf _ hc)

/-- From the output of synchronized merging and the sample bounds to the
literal streams for one input letter. Here `Y` indexes the large fibres.
For a given fibre the graph and seed remain fixed across all thresholds. -/
theorem high_from_merging (hr : RowValid row a g) (seedRow : I) (x : X)
    (target : Y → X) (F : Y → Finset G) (block : G → I) (delta : G → G)
    (present : K → I → I → Prop) (left right : K → I → I → G) (L : Y → List K)
    (hp : 0 < p) (hf : ∀ z, ∀ b ∈ F z, b • x = target z)
    (hd : ∀ z, ∀ b ∈ F z, delta b * a (block b) = b)
    (hrow : ∀ z i k, a i * g k ∈ F z → row i k (block (a i * g k)) (delta (a i * g k)))
    (hpair : ∀ k i j, present k i j →
      (left k i j * a i)⁻¹ * (right k i j * a j) = g k)
    (hfix : ∀ z, ∀ k ∈ L z, g k • x = x)
    (hsol : ∀ z, Solved present (F z) block (L z))
    (hsample : ∀ z, ∀ J : Finset I, (F z).card < 2 * (part (F z) block J).card →
      ∀ i, p * (F z).card ≤ 4 * m *
        ((Finset.univ : Finset K).filter fun k => a i * g k ∈ part (F z) block J).card) :
    ∃ s : Y → K × I × G, (∀ z, row seedRow (s z).1 (s z).2.1 (s z).2.2) ∧
      ∀ xs : List (I × Y), xs.Pairwise (fun b c => (F b.2).card ≥ (F c.2).card) →
      ∀ levels : ℕ, ∃ literals : ℕ → List X,
        (∀ u suffix, decode ∅ (fun _ => x)
              ((xs.filter fun b => decide (u < (F b.2).card)).map fun b =>
                highKeys row (edgesOf present left right (L b.2))
                  (s b.2).2.1 (s b.2).2.2 (target b.2) b.1)
              (literals u ++ suffix) =
            some ((xs.filter fun b => decide (u < (F b.2).card)).map fun b =>
              (a b.1)⁻¹ • target b.2, suffix)) ∧
        p * (∑ u ∈ Finset.range levels, (literals u).length) ≤
          4 * m * Fintype.card K := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice fun z =>
    seed_and_supply seedRow x (target z) (F z) block delta present left right (L z)
      hp (hf z) (hd z) (hrow z) (hsol z) (hsample z)
  refine ⟨s, fun z => (hs z).1, ?_⟩
  intro xs hw levels
  let pack : I × Y → High G I X := fun b =>
    ⟨b.1, target b.2, (F b.2).card, edgesOf present left right (L b.2),
      (s b.2).2.1, (s b.2).2.2⟩
  have hv : ∀ b ∈ xs.map pack, ∀ i j t, b.edges i j t → a j • x = t • (a i • x) := by
    intro b hb
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact edgesOf_valid (hfix v.2) hpair
  have hseed : ∀ b ∈ xs.map pack, (b.seed * a b.root) • x = b.y := by
    intro b hb
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    exact (hs v.2).2.1
  obtain ⟨literals, hdec, hcost⟩ := high_streams (p := p) (m := m) hr x (xs.map pack)
      (List.pairwise_map.mpr hw) hv hseed (by
        intro b hb
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        exact (hs v.2).2.2 v.1) levels
  refine ⟨literals, ?_, hcost⟩
  intro u suffix
  have h := hdec u suffix
  simp only [List.filter_map, List.map_map] at h
  exact h

end HighCase

/-- Low multiplicity from the sampled row counts alone. A row entry is
required precisely when its product lands back in the original set. -/
theorem low_from_sampling (hr : RowValid row a g)
    (A : Finset G) (hrow : ∀ i k, a i * g k ∈ A → ∃ j d, row i k j d)
    (S : Finset X) (images : I → X → X)
    (hi : ∀ j, ∀ z ∈ S, images j z = a j • z)
    (xs : List (Low I X)) (hw : xs.Pairwise (fun b c => b.wt ≥ c.wt))
    (hsample : ∀ b ∈ xs, p * b.wt ≤ 2 * m *
      ((Finset.univ : Finset K).filter fun k =>
        a b.i * g k ∈ A ∧ (a b.i * g k)⁻¹ • b.y ∈ S).card)
    (levels : ℕ) :
    ∃ literals : ℕ → List X,
      (∀ u suffix, decode ∅ Prod.snd
            ((xs.filter fun b => decide (u < b.wt)).map fun b =>
              lowKeys row S images b.y b.i)
            (literals u ++ suffix) =
          some ((xs.filter fun b => decide (u < b.wt)).map fun b =>
            (a b.i)⁻¹ • b.y, suffix)) ∧
      p * (∑ u ∈ Finset.range levels, (literals u).length) ≤
        2 * m * (Fintype.card K * S.card) := by
  apply low_streams hr S images hi xs hw _ levels
  intro b hb
  refine ⟨_, hsample b hb, ?_⟩
  intro k hk
  obtain ⟨ha, hs⟩ := (Finset.mem_filter.mp hk).2
  obtain ⟨j, d, he⟩ := hrow _ _ ha
  exact ⟨_, hs, j, d, he, by rw [← hr _ _ _ _ he, smul_inv_smul]⟩

end FromSampling

end
end Ramsey.Decoder
