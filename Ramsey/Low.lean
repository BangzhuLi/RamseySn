module

public import Ramsey.LowRun

@[expose] public section

/-!
# Constructing the complete family of low channels

The same block is used for every tuple in a public class. The independent
threshold records recover all requested output columns, selecting each
letter as prescribed by its frequency. Each block's table of images costs
only the number of its letters times the number of rows and field width.
-/

namespace Ramsey.LowSide
open Finset Ramsey.Transfer Ramsey.Common Ramsey.Budget
open Ramsey.Assembly Ramsey.Frequencies Ramsey.HighSort Ramsey.Transport
open scoped Classical
noncomputable section

variable {n m j B cutoff count : ℕ} {p : Parameters} {T : Tables n p}
  {centre : Fin count → Fin p.s → Sym n}

structure LowData (ins : ∀ x, Input n m cutoff p T (centre x)) where
  msg : (Fin p.q × Fin p.z) → Channel centre
  sets : ∀ x a, (msg a).selected x = pick p (ins x).A T.block cutoff m (.inr a)
  headers : ∀ x, (∑ a, ((msg a).header x).length) ≤
    Fintype.card (Fin p.q × Fin p.z) * p.τ +
    (∑ a, ((msg a).selected x).card) * (p.τ + 4*p.τ) + n*p.z*p.s*p.ν
  fresh : Fin count → Fin p.q → ℕ
  lowBound : ∀ x b, p.u * fresh x b ≤ 2 * m * (p.d * #{i | T.block i = b})
  lowSplit : ∀ x b, (∑ t, ((msg (b,t)).literals x).length) * p.ν ≤
    fresh x b * p.ν + tailBits p (ins x).A T.block cutoff m b

/-- Choose all local streams once per tuple and block. -/
def data (ins : ∀ x, Input n m cutoff p T (centre x)) (x : Fin count) (b : Fin p.q) :
    Run (centre x) (ins x) b :=
  Classical.choice (run_exists (ins x) b)

theorem size_bound (ins : ∀ x, Input n m cutoff p T (centre x))
    (x : Fin count) (b : Fin p.q) (t : Fin p.z) :
    ((data ins x b).frame t).tagged.length ≤ n := by
  rw [(data ins x b).size]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

def lane (cfg : Good p n m j B cutoff) (ins : ∀ x, Input n m cutoff p T (centre x))
    (b : Fin p.q) (t : Fin p.z) : Channel centre where
  Key := Fin p.d × Fin n
  initial := Prod.snd
  header := fun x => (Frame.header_exists cfg (blockSet T b)).choose ((data ins x b).frame t)
  selected := fun x => pick p (ins x).A T.block cutoff m (.inr (b,t))
  schedule := fun x => schedule ((data ins x b).frame t)
  keys := fun x => keyPlan T ((data ins x b).frame t)
  literals := fun x => (data ins x b).lit t
  publicData := by
    intro x y hp
    have he := (Frame.header_exists cfg (blockSet T b)).choose_spec.2
      _ _ (size_bound ins x b t) (size_bound ins y b t) hp
    refine ⟨congrArg _ he, ?_, congrArg _ he, congrArg _ he⟩
    ext z
    rw [(data ins x b).selected, (data ins y b).selected, he]
  requests := by
    intro x z hz i
    rw [(data ins x b).selected] at hz
    rw [schedule, List.mem_append, mem_expand, mem_expand]
    exact hz
  parse := fun x tail => (data ins x b).parse t tail

theorem lane_length (cfg : Good p n m j B cutoff) (ins : ∀ x, Input n m cutoff p T (centre x))
    (x : Fin count) (b : Fin p.q) (t : Fin p.z) :
    ((lane cfg ins b t).header x).length =
      p.τ + ((lane cfg ins b t).selected x).card * (p.τ+4*p.τ) + (blockSet T b).card*p.s*p.ν := by
  have h := (Frame.header_exists cfg (blockSet T b)).choose_spec.1 _ (size_bound ins x b t)
  rw [(data ins x b).size] at h
  exact h

/-- All slots, with the image charge summed over disjoint input blocks. -/
def build (cfg : Good p n m j B cutoff) (ins : ∀ x, Input n m cutoff p T (centre x)) :
    LowData ins where
  msg := fun a => lane cfg ins a.1 a.2
  sets := by rintro x ⟨b,t⟩; rfl
  headers := by
    intro x
    simp only [lane_length, sum_add_distrib, sum_const, card_univ, smul_eq_mul]
    rw [← sum_mul]
    apply Nat.add_le_add_left
    rw [Fintype.sum_prod_type]
    exact (block_image_cost T.block p.z p.s p.ν).trans (by rw [Fintype.card_fin]) |>.le
  fresh := fun x b => (data ins x b).fresh
  lowBound := fun x b => (data ins x b).bound
  lowSplit := fun x b => (data ins x b).split

end
end Ramsey.LowSide
