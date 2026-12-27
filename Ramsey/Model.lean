module

public import Ramsey.ChainModels
public import Ramsey.IndexLift

@[expose] public section

/-!
# A direct bound on small abstract kernel types in the symmetric group

An intermediate subgroup minimal above threshold t has a proper subgroup
of index at most n, by taking a point stabilizer and enlarging maximally.
The small subgroup is coded by its table. A single-generator lift reaches
the intermediate subgroup, and one more lift has index at most B/t.
This argument needs no enumeration theorem for abstract finite groups.
-/

namespace Ramsey.Model
open Ramsey.Scales Ramsey.Transfer
set_option autoImplicit false

theorem model_pool (n B t a d : ℕ) (hn : 0 < n) (ht : 2 ≤ t)
    (ha : B ≤ 2^a) (hd : t ≤ 2^d) :
    ∃ pool : Finset (Subgroup (Equiv.Perm (Fin n))),
      pool.card ≤ allCost n B t a d ∧
      (∀ H ∈ pool, Nat.card H ≤ B) ∧
      ∀ H : Subgroup (Equiv.Perm (Fin n)), Nat.card H ≤ B →
        ∃ K ∈ pool, Nonempty (K ≃* H) :=
  pool_of_lifts (by
    intro I F g f H h P T r A b
    exact lift_models F H P T r A b) n B t a d hn ht ha hd

/-- A family of small subgroups containing every relevant isomorphism type,
with the absolute exponent fixed before any Ramsey scale is chosen. -/
theorem models_eventually :
    ∃ N : ℕ, ∀ n ≥ N, let B := n * (tau n)^30;
      ∃ pool : Finset (Subgroup (Equiv.Perm (Fin n))),
        pool.card ≤ 2^(256 * ell n) ∧
        (∀ H ∈ pool, Nat.card H ≤ B) ∧
        ∀ H : Subgroup (Equiv.Perm (Fin n)), Nat.card H ≤ B →
          ∃ K ∈ pool, Nonempty (K ≃* H) := by
  obtain ⟨N,h⟩ := cost_eventually
  refine ⟨N+1, fun n hn => ?_⟩
  obtain ⟨t,a,d,ht,ha,hd,hc⟩ := h n (by omega)
  obtain ⟨P,hp,hs,he⟩ := model_pool n _ t a d (by omega) ht ha hd
  exact ⟨P,hp.trans hc,hs,he⟩

end Ramsey.Model
