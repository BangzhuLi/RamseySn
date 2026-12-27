module

public import Ramsey.Decoder
public import Ramsey.Profiles

@[expose] public section

/-!
# From the literal decoder to profiles

For one public record, each local header specifies selected letters,
a schedule of row requests and the visible keys for each request. Headers
can repeat across tuples. We turn the actual header and literal strings
into a finite alphabet by taking their image, so equal messages are
charged only once. No bound on the number of possible tuples is assumed.
-/

namespace Ramsey.Transport
open Finset Ramsey.Decoder Ramsey.Profiles Ramsey.Transfer
open scoped Classical
noncomputable section

/-- One local channel. The header specifies a schedule, in which every selected
letter is queried for every row. An empty key set forces a literal even for a
request below the low multiplicity cutoff. The key space and initial dictionary
are fixed for the channel. -/
structure Channel {n rows count : ℕ} (centre : Fin count → Fin rows → Sym n) where
  Key : Type
  initial : Key → Fin n
  header : Fin count → List Bool
  selected : Fin count → Finset (Fin n)
  schedule : Fin count → List (Fin rows × Fin n)
  keys : Fin count → List (Finset Key)
  literals : Fin count → List (Fin n)
  publicData : ∀ x y, List.IsPrefix (header x) (header y) →
    header x = header y ∧ selected x = selected y ∧
    schedule x = schedule y ∧ keys x = keys y
  requests : ∀ x, ∀ z ∈ selected x, ∀ j, (j,z) ∈ schedule x
  parse : ∀ x tail, decode ∅ initial (keys x) (literals x ++ tail) =
    some ((schedule x).map (fun q => (centre x q.1).symm q.2), tail)

namespace Channel
variable {n rows count width : ℕ} {centre : Fin count → Fin rows → Sym n}
  (C : Channel centre) (pack : Fin n ↪ (Fin width → Bool))

/-- Actual message with the set of natural-number coordinates it selects.
Only the first component is written. -/
def entry (x : Fin count) : List Bool × Finset ℕ :=
  (C.header x ++ fields pack (C.literals x), (C.selected x).image Fin.val)

theorem entry_length (x : Fin count) :
    (C.entry pack x).1.length = (C.header x).length + width * (C.literals x).length := by
  simp [entry, fields_length]

theorem mem_entry (x : Fin count) (z : Fin n) :
    z.val ∈ (C.entry pack x).2 ↔ z ∈ C.selected x := by
  simp [entry, Fin.val_inj]

theorem entry_within (x : Fin count) : (C.entry pack x).2 ⊆ range n := by
  intro i hi
  obtain ⟨z, _, rfl⟩ := mem_image.mp hi
  exact mem_range.mpr z.isLt

/-- Comparable messages have equal codewords and recover the same columns.
All information about the centre tuple enters through the suffix parser. -/
theorem entry_agreement (hw : 0 < width) (x y : Fin count)
    (hp : List.IsPrefix (C.entry pack x).1 (C.entry pack y).1) :
    C.entry pack x = C.entry pack y ∧
    ∀ i ∈ (C.entry pack x).2, column (centre x) i = column (centre y) i := by
  change List.IsPrefix (C.header x ++ fields pack (C.literals x))
    (C.header y ++ fields pack (C.literals y)) at hp
  have hh : C.header x = C.header y := by
    rcases List.prefix_or_prefix_of_prefix ((List.prefix_append _ _).trans hp)
        (List.prefix_append _ _) with h | h
    · exact (C.publicData x y h).1
    · exact (C.publicData y x h).1.symm
  obtain ⟨_, hsel, hs, hk⟩ := C.publicData x y (by rw [hh])
  rw [hh, List.prefix_append_right_inj] at hp
  have hx := C.parse x
  rw [hk] at hx
  obtain ⟨hl, hv⟩ := payload_unique hw hx (C.parse y) hp
  refine ⟨by simp only [entry, hh, hl, hsel], ?_⟩
  intro i hi
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
  rw [← hs] at hv
  funext j
  have e := List.map_eq_map_iff.mp hv (j,z) (C.requests x z hz j)
  simp only [column, dite_eq_left z.isLt]
  exact congrArg Fin.val e

/-- Finite alphabet comprising only messages attained on the chosen tuples. -/
def alphabet : Finset (List Bool × Finset ℕ) := univ.image (C.entry pack)

def number : ↥(C.alphabet pack) ≃ Fin (C.alphabet pack).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

def record (x : Fin count) : Fin (C.alphabet pack).card :=
  C.number pack ⟨C.entry pack x, mem_image_of_mem _ (mem_univ x)⟩

def readBack (u : Fin (C.alphabet pack).card) : List Bool × Finset ℕ :=
  ((C.number pack).symm u).val

theorem read_record (x : Fin count) :
    C.readBack pack (C.record pack x) = C.entry pack x := by
  simp [readBack, record]

theorem prefix_free (hw : 0 < width) (u v : Fin (C.alphabet pack).card)
    (hp : List.IsPrefix (C.readBack pack u).1 (C.readBack pack v).1) : u = v := by
  have hu : C.readBack pack u ∈ C.alphabet pack := ((C.number pack).symm u).property
  have hv : C.readBack pack v ∈ C.alphabet pack := ((C.number pack).symm v).property
  obtain ⟨x, _, hx⟩ := mem_image.mp hu
  obtain ⟨y, _, hy⟩ := mem_image.mp hv
  rw [← hx, ← hy] at hp
  have he := (C.entry_agreement pack hw x y hp).1
  rw [hx, hy] at he
  exact (C.number pack).symm.injective (Subtype.ext he)

theorem recover (hw : 0 < width) (x y : Fin count)
    (h : C.record pack x = C.record pack y) :
    ∀ i ∈ (C.readBack pack (C.record pack x)).2,
      column (centre x) i = column (centre y) i := by
  have he := congrArg (C.readBack pack) h
  rw [C.read_record, C.read_record] at he
  rw [C.read_record]
  apply (C.entry_agreement pack hw x y _).2
  rw [he]

end Channel

/-- Input to the transport step. The budget is the sum of header bits and
the widths of literal fields, prior to constructing a prefix-free alphabet. -/
structure StreamProfile (n m B : ℕ) where
  rows : ℕ
  dict : Finset (Sym n)
  small : rows * dict.card ≤ n ^ 5
  count : ℕ
  centre : Fin count → Fin rows → Sym n
  unique : Function.Injective centre
  channels : ℕ
  message : Fin channels → Channel centre
  covers : ∀ x z, m ≤ #{a | z ∈ (message a).selected x}
  width : ℕ
  positive : 0 < width
  enough : n ≤ 2 ^ width
  budget : ∀ x, (∑ a, (((message a).header x).length +
    width * ((message a).literals x).length)) ≤ B * m

namespace StreamProfile
variable {n m B : ℕ} (P : StreamProfile n m B)

def pack : Fin n ↪ (Fin P.width → Bool) :=
  (fields_exist (X := Fin n) (width := P.width) (by simpa using P.enough)).some

/-- The exact profile used in the entropy and container theorems. The row
count, dictionary and centre tuples are unchanged. -/
def toProfile : Profile n m B where
  rows := P.rows
  dict := P.dict
  small := P.small
  count := P.count
  centre := P.centre
  unique := P.unique
  channels := P.channels
  alphabet := fun a => ((P.message a).alphabet P.pack).card
  record := fun a => (P.message a).record P.pack
  select := fun a u => ((P.message a).readBack P.pack u).2
  code := fun a u => ((P.message a).readBack P.pack u).1
  prefixFree := fun a => (P.message a).prefix_free P.pack P.positive
  within := by
    intro a x
    rw [Channel.read_record]
    exact (P.message a).entry_within P.pack x
  covers := by
    intro x i hi
    let z : Fin n := ⟨i, hi⟩
    have hm (a : Fin P.channels) :
        i ∈ ((P.message a).readBack P.pack ((P.message a).record P.pack x)).2 ↔
        z ∈ (P.message a).selected x := by
      rw [Channel.read_record]
      exact (P.message a).mem_entry P.pack x z
    simpa only [hm] using P.covers x z
  recover := fun a => (P.message a).recover P.pack P.positive
  budget := by
    intro x
    simp only [Channel.read_record, Channel.entry_length]
    exact P.budget x

/-- End of the finite transport and entropy calculation for a single
public record. -/
theorem count_le (hm : 0 < m) : P.count ≤ 2 ^ B :=
  P.toProfile.count_le hm

end StreamProfile
end
end Ramsey.Transport
