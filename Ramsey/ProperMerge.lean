module

public import Ramsey.Proper
public import Ramsey.Merging
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Deterministic merging of successful roots

Only components meeting a successful root are counted. Each small such
component sees a positive fraction of the entire colour universe on edges
to other counted components. An averaging step followed by an elementary
halving argument gives a giant component with logarithmic overhead.
-/
namespace Ramsey.Proper
open Finset
open scoped Classical
noncomputable section

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem compress {δ ε : Type*} [DecidableEq δ] [DecidableEq ε]
    (F H : Finset δ) (p : δ → ε) (hh : H ⊆ F)
    (hj : ∀ a ∈ H, ∃ b ∈ H, a ≠ b ∧ p a = p b) :
    2 * (F.image p).card + H.card ≤ 2 * F.card := by
  have h := Merging.halving H id p (fun _ _ _ _ he => congrArg p he) hj
  rw [image_id] at h
  have hc := card_union_le (H.image p) ((F \ H).image p)
  rw [← image_union,union_sdiff_of_subset hh] at hc
  have hd := card_image_le (f := p) (s := F \ H)
  rw [card_sdiff_of_subset hh] at hd
  have := card_le_card hh
  omega

def ends (V : Finset α) (f : α → α → β) (S : Finset β) (x y : α) : Prop :=
  x ∈ V ∧ y ∈ V ∧ f x y ∈ S

def region (V : Finset α) (f : α → α → β) (S : Finset β) (x : α) : Finset α :=
  V.filter (Relation.EqvGen (ends V f S) x)

def parts (V : Finset α) (f : α → α → β) (S : Finset β) (G : Finset α) : Finset (Finset α) :=
  G.image (region V f S)

variable {V G : Finset α} {f : α → α → β} {S T : Finset β}
    {x y : α} {k : ℕ}

omit [DecidableEq α] [DecidableEq β] in
theorem own (f : α → α → β) (S : Finset β) (hx : x ∈ V) : x ∈ region V f S x :=
  mem_filter.mpr ⟨hx,.refl _⟩

omit [DecidableEq α] [DecidableEq β] in
theorem grow_region (h : S ⊆ T) (hy : y ∈ region V f S x) : y ∈ region V f T x := by
  obtain ⟨hv, he⟩ := mem_filter.mp hy
  have hrel : ends V f S ≤ ends V f T := fun _ _ e => ⟨e.1,e.2.1,h e.2.2⟩
  exact mem_filter.mpr ⟨hv,Relation.EqvGen.mono hrel _ _ he⟩

omit [DecidableEq α] [DecidableEq β] in
theorem region_link (hy : y ∈ region V f S x) : region V f S x = region V f S y := by
  have h := (mem_filter.mp hy).2
  ext z
  simp only [region,mem_filter]
  exact ⟨fun e => ⟨e.1,.trans _ _ _ (.symm _ _ h) e.2⟩,
    fun e => ⟨e.1,.trans _ _ _ h e.2⟩⟩

omit [DecidableEq α] in
theorem from_root (hx : x ∈ G) (hg : G ⊆ V) (h : Progress V f k {x} S)
    (hst : S ⊆ T) :
    ∃ B ⊆ region V f T x, k ≤ 32 * B.card ∧ Rich V f B := by
  refine h _ (filter_subset _ _) (singleton_subset_iff.mpr (own f T (hg hx))) ?_
  intro a ha b hb hf
  obtain ⟨hav,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hb,.trans _ _ _ he (.rel _ _ ⟨hav,hb,hst hf⟩)⟩

def touch (F : Finset (Finset α)) (f : α → α → β) (C : Finset α) (g : β) : Prop :=
  ∃ D ∈ F, C ≠ D ∧ (g ∈ palette f C D ∨ g ∈ palette f D C)

theorem touch_many (h : Balanced V f k) (hg : G ⊆ V)
    (hbig : 8*(V \ G).card ≤ V.card)
    (hr : ∀ x ∈ G, Progress V f k {x} S) (hst : S ⊆ T)
    (C : Finset α) (hc : C ∈ parts V f T G) (hsmall : 4*C.card < V.card) :
    (palette f V V).card ≤ 768 * ((palette f V V).filter (touch (parts V f T G) f C)).card := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  let C := region V f T x
  obtain ⟨B,hb,hbs,hrb⟩ := from_root hx hg (hr x hx) hst
  have hu : V \ (G \ C) ⊆ V \ G ∪ C := by
    intro a ha
    obtain ⟨hav,hh⟩ := mem_sdiff.mp ha
    by_cases h' : a ∈ G
    · exact mem_union_right _ (by_contra fun e => hh (mem_sdiff.mpr ⟨h',e⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hav,h'⟩)
  have hl := (card_le_card hu).trans (card_union_le _ _)
  change 4*C.card < _ at hsmall
  have hc' : 8*(V \ (G \ C)).card ≤ 3*V.card := by omega
  have hd := palette_delete f B V (G \ C)
  have he : B.card*V.card ≤ 8 * (palette f B (G \ C)).card := by
    unfold Rich at hrb
    nlinarith [Nat.mul_le_mul_left B.card hc']
  have hsub : palette f B (G \ C) ⊆
      (palette f V V).filter (touch (parts V f T G) f C) := by
    intro g hh
    obtain ⟨a,ha,b,hb',rfl⟩ := mem_palette.mp hh
    obtain ⟨hbg,hbc⟩ := mem_sdiff.mp hb'
    have hbv := hg hbg
    have hown := own f T hbv
    exact mem_filter.mpr ⟨mem_palette.mpr ⟨a,(mem_filter.mp (hb ha)).1,b,hbv,rfl⟩,
      region V f T b, mem_image_of_mem _ hbg, fun eq => hbc (eq.symm ▸ hown),
      Or.inl (mem_palette.mpr ⟨a,hb ha,b,hown,rfl⟩)⟩
  change _ ≤ 768 * ((palette f V V).filter (touch (parts V f T G) f C)).card
  have hcard := card_le_card hsub
  nlinarith [h.total,Nat.mul_le_mul_right V.card hbs]

omit [DecidableEq β] in
private theorem remap (_hg : G ⊆ V) (hst : S ⊆ T) (C : Finset α)
    (hc : C ∈ parts V f S G) (u : α) (hu : u ∈ C) :
    C.biUnion (region V f T) = region V f T u := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  apply Subset.antisymm
  · intro z hz
    obtain ⟨y,hy,hz⟩ := mem_biUnion.mp hz
    rw [← region_link (grow_region hst hu),region_link (grow_region hst hy)]
    exact hz
  · intro z hz
    exact mem_biUnion.mpr ⟨u,hu,hz⟩

private theorem step_parts (hg : G ⊆ V) (g : β) :
    2 * (parts V f (insert g T) G).card +
      ((parts V f T G).filter (fun C => touch (parts V f T G) f C g)).card ≤
        2 * (parts V f T G).card := by
  let F := parts V f T G
  let p (C : Finset α) := C.biUnion (region V f (insert g T))
  have hst : T ⊆ insert g T := subset_insert _ _
  have hm (x : α) (hx : x ∈ G) :
      p (region V f T x) = region V f (insert g T) x :=
    remap hg hst _ (mem_image_of_mem _ hx) x (own f T (hg hx))
  have he : F.image p = parts V f (insert g T) G := by
    unfold F parts
    rw [image_image]
    exact image_congr hm
  have hp (C D : Finset α) (hc : C ∈ F) (hd : D ∈ F) (hl : g ∈ palette f C D) :
      p C = p D := by
    obtain ⟨x,hx,y,hy,hh⟩ := mem_palette.mp hl
    have hv (Y : Finset α) (hY : Y ∈ F) : Y ⊆ V := by
      obtain ⟨z,_,rfl⟩ := mem_image.mp hY
      exact filter_subset _ _
    have hxv := hv _ hc hx
    have hyv := hv _ hd hy
    unfold p
    rw [remap hg hst C hc x hx,remap hg hst D hd y hy]
    exact region_link (mem_filter.mpr ⟨hyv,.rel _ _ ⟨hxv,hyv,mem_insert.mpr (Or.inl hh)⟩⟩)
  rw [← he]
  apply compress _ _ p (filter_subset _ _)
  intro C hC
  obtain ⟨hc,D,hd,hn,hh⟩ := mem_filter.mp hC
  refine ⟨D,mem_filter.mpr ⟨hd,C,hc,Ne.symm hn,hh.symm⟩,hn,?_⟩
  exact hh.elim (hp C D hc hd) (fun he => (hp D C hd hc he).symm)

def Giant (V : Finset α) (f : α → α → β) (T : Finset β) (G : Finset α) : Prop :=
  ∃ C ∈ parts V f T G, V.card ≤ 4 * C.card

theorem contraction (h : Balanced V f k) (hg : G ⊆ V)
    (hbig : 8*(V \ G).card ≤ V.card)
    (hr : ∀ x ∈ G, Progress V f k {x} S)
    (hst : S ⊆ T) (hv : V.Nonempty) (hn : ¬ Giant V f T G) :
    ∃ g ∈ palette f V V, 1536 * (parts V f (insert g T) G).card ≤
      1535 * (parts V f T G).card := by
  obtain ⟨x,hx⟩ := hv
  have hne : (palette f V V).Nonempty := ⟨f x x,mem_palette.mpr ⟨x,hx,x,hx,rfl⟩⟩
  have hd (C : Finset α) (hc : C ∈ parts V f T G) :=
    touch_many h hg hbig hr hst C hc (lt_of_not_ge fun he => hn ⟨C,hc,he⟩)
  obtain ⟨g,hg',hsize⟩ := Merging.greedy_step (parts V f T G)
    (palette f V V) (touch (parts V f T G) f) 768 hne hd
  refine ⟨g,hg',?_⟩
  have := step_parts (f:=f) (T:=T) hg g
  omega

private theorem phase (h : Balanced V f k) (hg : G ⊆ V)
    (hbig : 8*(V \ G).card ≤ V.card)
    (hr : ∀ x ∈ G, Progress V f k {x} S)
    (hst : S ⊆ T) (ht : T ⊆ palette f V V) (hv : V.Nonempty) (j : ℕ) :
    ∃ U ⊆ palette f V V, T ⊆ U ∧ U.card ≤ T.card+j ∧
    (Giant V f U G ∨ (1536 + j) * (parts V f U G).card ≤
      1536 * (parts V f T G).card) := by
  induction j with
  | zero => exact ⟨T,ht,Subset.rfl,le_rfl,Or.inr (by simp)⟩
  | succ j ih =>
    obtain ⟨U,hu,htu,hcu,hg'⟩ := ih
    by_cases hG : Giant V f U G
    · exact ⟨U,hu,htu,by omega,Or.inl hG⟩
    obtain ⟨g,hg₁,hg₂⟩ := contraction h hg hbig hr (hst.trans htu) hv hG
    refine ⟨insert g U,insert_subset hg₁ hu,htu.trans (subset_insert _ _),
      (card_insert_le _ _).trans (by omega),Or.inr ?_⟩
    apply le_trans _ (hg'.resolve_left hG)
    have hc : (parts V f (insert g U) G).card ≤ (parts V f U G).card := by omega
    have := Nat.mul_le_mul_left j hc
    rw [← Nat.add_assoc,Nat.add_mul,Nat.add_mul 1536 j,Nat.add_mul 1536 j,one_mul]
    omega

private theorem rounds (h : Balanced V f k) (hg : G ⊆ V)
    (hbig : 8*(V \ G).card ≤ V.card) (hr : ∀ x ∈ G, Progress V f k {x} S)
    (hs : S ⊆ palette f V V) (hv : V.Nonempty) (j : ℕ) :
    ∃ T ⊆ palette f V V, S ⊆ T ∧ T.card ≤ S.card+1536*j ∧
    (Giant V f T G ∨ 2^j * (parts V f T G).card ≤ V.card) := by
  induction j with
  | zero =>
    refine ⟨S,hs,Subset.rfl,by simp,Or.inr ?_⟩
    rw [pow_zero,one_mul]
    exact card_image_le.trans (card_le_card hg)
  | succ j ih =>
    obtain ⟨T,ht,hst,hct,hG⟩ := ih
    rcases hG with hG | hG
    · exact ⟨T,ht,hst,by omega,Or.inl hG⟩
    obtain ⟨U,hu,htu,hcu,hU⟩ := phase h hg hbig hr hst ht hv 1536
    refine ⟨U,hu,hst.trans htu,?_,hU.imp_right ?_⟩
    · rw [Nat.mul_succ,← Nat.add_assoc]
      exact hcu.trans (Nat.add_le_add_right hct _)
    intro hp
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (show 2 * (parts V f U G).card ≤
      (parts V f T G).card by omega)).trans hG

/-- A connected part on one quarter of the vertices with only a linear
number of colour names plus a logarithmic overhead. -/
theorem giant (h : Balanced V f k) (hm : 64 ≤ V.card) (hk : 1 ≤ k) :
    ∃ C T, C ⊆ V ∧ V.card ≤ 4*C.card ∧ T ⊆ palette f V V ∧
      T.card ≤ 400*k + 1536*(Nat.log 2 V.card + 1) ∧
      ∀ x ∈ C, ∀ y ∈ C, Relation.EqvGen (ends V f T) x y := by
  obtain ⟨S,hs,hcs,G,hg,hbig,hr⟩ := many_roots h hm hk
  obtain ⟨T,ht,_,hct,hG⟩ := rounds h hg hbig hr hs (card_pos.mp (by omega)) (Nat.log 2 V.card + 1)
  have hG' : Giant V f T G := by
    refine hG.resolve_right ?_
    intro hu
    have hc : 0 < G.card := by
      rw [card_sdiff_of_subset hg] at hbig
      omega
    have hp : 0 < (parts V f T G).card := card_pos.mpr
      (image_nonempty.mpr (card_pos.mp hc))
    have hle := (Nat.le_mul_of_pos_right _ hp).trans hu
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) V.card).not_ge hle
  obtain ⟨C,hC,hc⟩ := hG'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hC
  refine ⟨_,T,filter_subset _ _,hc,ht,hct.trans (Nat.add_le_add_right hcs _),?_⟩
  intro a ha b hb
  exact .trans _ _ _ (.symm _ _ (mem_filter.mp ha).2) (mem_filter.mp hb).2

end
end Ramsey.Proper
