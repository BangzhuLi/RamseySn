module
public import EffectiveBGT.ProjectedMeet

/-! A short representative with the same image at the origin. Its
conjugation action can be estimated algebraically in the permutation
group, then evaluated using the local multiplication law. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Local Gap
open scoped Pointwise

set_option exponentiation.threshold 5000
set_option maxRecDepth 16384

variable {G : Type} [DecidableEq G] {L : Local G} {K : Budget} {A : Finset G}
  [Fintype (Window L A)] {h : L.Covered K A} {S T : Finset (Perm (Window L A))}
  {a x y z g w b : Perm (Window L A)} {k i j l m n p r : ℕ}

omit [DecidableEq G] [Fintype (Window L A)] in
theorem conjugate_value (aw : Acts h w 4 22) (ag : Acts h g 4 38)
    (ab : Acts h b 4 38) (eq : atId h w = atId h x) :
    atId h (w⁻¹*g*w*b) =
      L.total (L.inv (atId h x)) (L.total (L.total (atId h g) (atId h x)) (atId h b)) := by
  have inv := aw.inv (by decide) (r := 18) (by decide) (by decide)
  have gw : Acts h (g*w) 8 12 := ag.mul aw (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have gwb : Acts h (g*w*b) 12 4 := gw.mul ab (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [mul_assoc w⁻¹,mul_assoc w⁻¹,inv.total gwb.loc (by decide) (by decide),
    aw.inv_point (by decide) (by decide) (by decide),gw.total ab.loc (by decide) (by decide),
    ag.total aw.loc (by decide) (by decide),eq]

namespace Band
variable (P : Band h S T k i n)
include P

theorem pool (ij : j ≤ i+4*200) (mn : m ≤ n*k^2500+n) (rr : r ≤ 200)
    (hx : x ∈ Pool S T j m r) : Acts h x 4 38 :=
  P.act x (pool_mono P.s P.t ij mn rr hx)

theorem spin (ij : j ≤ i+4*200) (mn : m ≤ n*k^2500+n)
    (hx : x ∈ (Gap.spin S T j)^m) : Acts h x 4 38 :=
  P.pool ij mn (by decide : 0 ≤ 200) (mem_mul.mpr ⟨_,hx,1,one_mem_pow P.s.unit,mul_one _⟩)

theorem padded (hx : x ∈ S^r) (le : r ≤ 200) : Acts h x 4 38 :=
  P.pool (j := i) (m := 0) (by omega) (by omega) le (mem_mul.mpr
    ⟨1,one_mem_pow (spin_alpha P.s P.t i).unit,x,hx,one_mul _⟩)

theorem representative (ha : a ∈ (Gap.spin S T (i+4*200))^(n*k^2500))
    (hx : x ∈ S^200) :
    ∃ w, Acts h w 4 22 ∧ atId h w = atId h (a*x) ∧
      ∀ g ∈ T, ∀ m : ℕ, w⁻¹*g^m*w ∈ (Gap.spin S T (i+3*200))^(4*n+m) := by
  obtain ⟨y,hy,z,hz,e⟩ := pool_meet P.s P.t (by omega) P.grow ha
  have short {p} (hp : p ∈ Pool S T i n 200) : Acts h p 4 38 :=
    P.pool (by omega) (by omega) le_rfl hp
  have ag := agree_right (P.spin le_rfl (by omega) ha) (short hy) (short hz) (P.padded hx le_rfl) e
  have ax := P.pool le_rfl (Nat.le_add_right _ _) le_rfl
    (show a*x ∈ Pool S T (i+4*200) (n*k^2500) 200 from mul_mem_mul ha hx)
  refine ⟨z*y⁻¹*x,⟨ag.2 ▸ ax.loc,ag.1.app⟩,ag.2.symm,?_⟩
  obtain ⟨u,hu,v,hv,w,hw,eq⟩ := pool_form P.s P.t hy hz
  rw [eq]
  exact fun _ hg m => compressed_conj (R := 200) (i := i) (n := n) P.s P.t hu hv hw hx hg m

theorem short_conj (room : 2*72*p ≤ n*k^2500) (hx : x ∈ (slab S T (i+3*200) 1 p)^72) :
    ∃ w, Acts h w 4 22 ∧ atId h w = atId h x ∧
      ∀ g ∈ T, ∀ m : ℕ, w⁻¹*g^m*w ∈ (Gap.spin S T (i+3*200))^(4*n+m) := by
  have a := slab_pool P.s P.t (i := i) (by decide : 72*1 ≤ 200) room hx
  obtain ⟨v,hv,r,hr,rfl⟩ := mem_mul.mp a
  exact P.representative hv hr

end Band

end BGT.Root
