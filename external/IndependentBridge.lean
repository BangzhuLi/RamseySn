import EffectiveBGT.QuasipolyBGT
import EffectiveBGT.ProgressionSubgroup

/- Independently stated global word-box consequence. This file is outside the
   author's library. We use mathematical groups, a finite subgroup and
   ordinary signed word products, rather than Local or CosetNormal in the
   conclusion. -/
open scoped Pointwise
open Classical
namespace IndependentAudit
open BGT BGT.Global BGT.Global.Window
open Subgroup

def Fits {r : ℕ} (N : Fin r → ℝ) (w : List (Fin r × Bool)) : Prop :=
  ∀ i, ((w.filter (fun a => a.1 == i)).length : ℝ) ≤ N i

def wordValue {G : Type} [Group G] {r : ℕ}
    (v : Fin r → G) (w : List (Fin r × Bool)) : G :=
  (w.map fun a => if a.2 then v a.1 else (v a.1)⁻¹).prod

theorem map_eval {G M : Type} [Group G] [Group M] {r : ℕ}
    (f : G →* M) (v : Fin r → G) (w : Local.Word r) :
    f (Window.eval v w) = Window.eval (fun i => f (v i)) w := by
  induction w with
  | nil => simp [Window.eval]
  | cons a w ih =>
    change f (Window.signed v a * Window.eval v w) =
      Window.signed (fun i => f (v i)) a * Window.eval (fun i => f (v i)) w
    rw [map_mul, ih]
    congr 1
    unfold Window.signed
    split <;> simp_all

theorem coset_word_box {G : Type} [Group G] {r s : ℕ} {C : ℝ}
    {P : Finset G} (h : CosetNormal (Global.total G) P r s C) :
    ∃ (H : Subgroup G) (v : Fin r → G) (N : Fin r → ℝ),
      Finite H ∧ (H : Set G) ⊆ P ∧
      (∀ i, 0 < N i) ∧ (∀ i, v i ∈ Subgroup.normalizer H) ∧
      ∀ x : G, x ∈ P ↔ ∃ w : List (Fin r × Bool),
        Fits N w ∧ ∃ h ∈ H, wordValue v w * h = x := by
  classical
  obtain ⟨Q,D,B,⟨_,u,N,pos,box,_,_,_,_,_⟩,mem⟩ := h
  choose v hv ev using fun i => D.onto (u i)
  let H := kernel D
  let U := Subgroup.closure ((H : Set G) ∪ Set.range v)
  have sub : H ≤ U := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have vin (i : Fin r) : v i ∈ U := Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)
  let I := H.subgroupOf U
  have norm : U ≤ Subgroup.normalizer H := by
    apply (Subgroup.closure_le _).mpr
    rintro x (hx|⟨i,rfl⟩)
    · exact normalizes D (D.inW hx)
    exact normalizes D (hv i)
  let : I.Normal := normal_subgroupOf_of_le_normalizer norm
  let f := QuotientGroup.mk' I
  have kill : H.subgroupOf U ≤ f.ker := (QuotientGroup.ker_mk' I).ge
  let vU : Fin r → U := fun i => ⟨v i,vin i⟩
  let g := fun i => f (vU i)
  have lift (i : Fin r) : Represents D f (u i) (g i) :=
    ⟨vU i,hv i,ev i,rfl⟩
  have eval_map (w : Local.Word r) : f (Window.eval vU w) = Window.eval g w :=
    map_eval f vU w
  have eval_val (w : Local.Word r) :
      U.subtype (Window.eval vU w) = wordValue v w :=
    map_eval U.subtype vU w
  have equal_left (a b : U) (e : f a = f b) : a * b⁻¹ ∈ I := by
    apply (QuotientGroup.eq_one_iff _).mp
    change f (a * b⁻¹) = 1
    rw [map_mul,map_inv,e,mul_inv_cancel]
  have equal_right (a b : U) (e : f a = f b) : b⁻¹ * a ∈ I := by
    apply (QuotientGroup.eq_one_iff _).mp
    change f (b⁻¹ * a) = 1
    rw [map_mul,map_inv,e,inv_mul_cancel]
  have identity_mem : D.quotient.e ∈ B := by
    have fit : Local.Fits N [] := fun i => by simpa using (pos i).le
    obtain ⟨q,prod⟩ := box.1 [] fit
    have qmem := (box.2 q).mpr ⟨[],fit,prod⟩
    rw [prod.nil _] at qmem
    exact qmem
  have kernel_in : (H : Set G) ⊆ P := by
    intro x hx
    exact (mem x).mpr ⟨D.inW hx,(kernel_pi D hx).symm ▸ identity_mem⟩
  have finH : Finite H := Finite.of_injective
    (fun x : H => (⟨x.val,x.property⟩ : ↥D.H))
    (fun a b h => Subtype.ext (congrArg (fun z : ↥D.H => z.val) h))
  refine ⟨H,v,N,finH,kernel_in,pos,fun i => normalizes D (hv i),?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨wx,bx⟩ := (mem x).mp hx
    obtain ⟨w,fit,prod⟩ := (box.2 _).mp bx
    obtain ⟨b,e⟩ := transfer D f sub kill (word D f sub kill lift w prod) wx rfl
    let z := Window.eval vU w
    have hI := equal_right (⟨x,b⟩ : U) z (e.trans (eval_map w).symm)
    have hH : (z : G)⁻¹ * x ∈ H := hI
    refine ⟨w,fit,(z : G)⁻¹ * x,hH,?_⟩
    rw [← eval_val w]
    change (z : G) * ((z : G)⁻¹ * x) = x
    simp
  · rintro ⟨w,fit,h,hH,rfl⟩
    obtain ⟨q,prod⟩ := box.1 w fit
    have qmem := (box.2 q).mpr ⟨w,fit,prod⟩
    obtain ⟨b,bW,bq,bf⟩ := word D f sub kill lift w prod
    let z := Window.eval vU w * (⟨h,sub hH⟩ : U)
    have he : f z = f b := by
      have hk : f (⟨h,sub hH⟩ : U) = 1 := kill hH
      change f (Window.eval vU w * (⟨h,sub hH⟩ : U)) = f b
      rw [map_mul,hk,mul_one,eval_map,bf]
    have hI := equal_left z b he
    have hK : (z : G) * (b : G)⁻¹ ∈ H := hI
    have zW : (z : G) ∈ D.W := by
      rw [← D.saturated.2]
      exact ⟨_,hK,b,bW,by change (z : G) * (b : G)⁻¹ * (b : G) = (z : G); simp⟩
    have zq : D.π z = q := by
      rw [← bq]
      exact (D.fibers z zW b bW).mpr ⟨_,hK,rfl⟩
    have hz : (z : G) = wordValue v w * h := by
      change U.subtype (Window.eval vU w) * h = _
      rw [eval_val w]
    rw [← hz]
    exact (mem _).mpr ⟨zW,zq.symm ▸ qmem⟩

theorem global_word_box_quasipoly {G : Type} [Group G] [DecidableEq G]
    (A : Finset G) (K : ℝ) (hk : 1 ≤ K)
    (one : (1:G) ∈ A) (inv : ∀ a ∈ A, a⁻¹ ∈ A)
    (cover : ∃ X : Finset G, (1:G) ∈ X ∧ (∀ a ∈ X, a⁻¹ ∈ X) ∧
      X ⊆ A^3 ∧ (X.card : ℝ) ≤ K ∧ A^2 ⊆ X*A) :
    let k : ℕ := max 2 ⌈K⌉₊
    let u : ℕ := max (2^32) (Nat.clog 2 k)
    ∃ (P X : Finset G) (r : ℕ) (H : Subgroup G)
      (v : Fin r → G) (N : Fin r → ℝ),
      P.Nonempty ∧ P ⊆ A^4 ∧ X ⊆ A ∧ A ⊆ X*P ∧
      X.card ≤ 2^(u^23120000) ∧ r ≤ u^11560000 ∧
      Finite H ∧ (H : Set G) ⊆ P ∧
      (∀ i, 0 < N i) ∧ (∀ i, v i ∈ Subgroup.normalizer H) ∧
      ∀ x : G, x ∈ P ↔ ∃ w : List (Fin r × Bool),
        Fits N w ∧ ∃ h ∈ H, wordValue v w * h = x := by
  dsimp only
  have ap := Global.approx one inv cover
  obtain ⟨P,r,s,C,ne,sub,_,⟨X,xs,xc,cov⟩,rk,_,_,normal⟩ :=
    BGT.theorem11Quasipoly K hk G (Global.total G) A ap
  obtain ⟨H,v,N,fin,kin,pos,norm,box⟩ := coset_word_box normal
  have psub : P ⊆ A^4 := by
    rw [Global.power] at sub
    exact sub
  exact ⟨P,X,r,H,v,N,ne,psub,xs,fun x hx => Finset.mem_mul.mpr (cov hx),
    xc,rk,fin,kin,pos,norm,box⟩

#print axioms IndependentAudit.coset_word_box
#print axioms IndependentAudit.global_word_box_quasipoly
#print axioms BGT.theorem11Quasipoly
end IndependentAudit
