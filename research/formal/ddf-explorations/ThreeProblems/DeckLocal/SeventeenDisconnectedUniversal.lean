import DeckLocal.SeventeenDisconnectedGeometry
import DeckLocal.SeventeenDisconnectedMarked
import DeckLocal.SeventeenDisconnectedFactor
import DeckLocal.ComponentsParallelData

/-! Recovering a parallel factor that contains a point comparable with all
other points of the factor and having a unique ambient joint degree pair. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {A B : Type} [Fintype A] [Fintype B]

noncomputable def portion (P : CausalSet A) (S : Set A) : CausalSet S :=
  ⟨restrict P.before S,fun _ => P.irrefl _,fun h j => P.trans h j,fun _ _ => Set.toFinite _⟩

instance (P : CausalSet A) [d : DecidableRel P.before] (S : Set A) : DecidableRel (portion P S).before :=
  fun x y => d x.val y.val

open scoped Classical in
theorem cut_color (P : CausalSet A) [DecidableRel P.before] {S : Set A}
    (cut : matchesCut False False P.before S) (x : S) :
    color P.before x.val=color (portion P S).before x := by
  classical
  refine Prod.ext (((outDeg_congr (cutIso cut) (.inl x)).symm).trans ?_)
    (((inDeg_congr (cutIso cut) (.inl x)).symm).trans ?_)
  · simp [out_left]
    exact filter_card_irrel ..
  · simp [in_left]
    exact filter_card_irrel ..

theorem degree_area (P : CausalSet A) [DecidableRel P.before] (x : A) :
    (color P.before x).1+(color P.before x).2+1≤Fintype.card A ∧
    ((color P.before x).1+(color P.before x).2+1=Fintype.card A ↔
      ∀ y,y≠x → P.before x y ∨ P.before y x) := by
  classical
  let U := univ.filter (P.before x)
  let V := univ.filter (fun y => P.before y x)
  have dis : Disjoint U V := disjoint_left.mpr (fun z zu zv => P.asymm (mem_filter.mp zu).2 (mem_filter.mp zv).2)
  have sub : U∪V⊆univ.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    rcases mem_union.mp hy with hu|hv
    · exact P.irrefl _ (mem_filter.mp hu).2
    · exact P.irrefl _ (mem_filter.mp hv).2
  have size := card_erase_add_one (mem_univ x)
  rw [card_univ] at size
  have sum := card_union_of_disjoint dis
  have low := card_le_card sub
  change _ ∧ (U.card+V.card+1=Fintype.card A ↔ _)
  refine ⟨by change U.card+V.card+1≤_; omega,?_,?_⟩
  · intro eq y ne
    have all := eq_of_subset_of_card_le sub (by omega)
    have mem : y∈U∪V := all ▸ mem_erase.mpr ⟨ne,mem_univ _⟩
    rcases mem_union.mp mem with hu|hv
    · exact Or.inl (mem_filter.mp hu).2
    · exact Or.inr (mem_filter.mp hv).2
  · intro all
    have sup : univ.erase x⊆U∪V := by
      intro y hy
      rcases all y (mem_erase.mp hy).1 with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := card_le_card sup
    omega

theorem eligible_of_embedding {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (f : r ↪r s) (i : A) : eligible (color r i) (color s (f i)) := by
  classical
  have out : (univ.filter (r i)).map f.toEmbedding ⊆ univ.filter (s (f i)) := by
    intro z h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,f.map_rel_iff.mpr (mem_filter.mp hj).2⟩
  have inn : (univ.filter (fun j => r j i)).map f.toEmbedding ⊆ univ.filter (fun q => s q (f i)) := by
    intro z h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,f.map_rel_iff.mpr (mem_filter.mp hj).2⟩
  exact ⟨by simpa [color,outDeg] using card_le_card out,by simpa [color,inDeg] using card_le_card inn⟩

omit [Fintype A] in
theorem clr_compl {r : A → A → Prop} {S : Set A} (c : matchesCut False False r S) :
    matchesCut False False r Sᶜ := fun x hx y hy => ⟨(c y (Classical.byContradiction hy) x hx).2,
      (c y (Classical.byContradiction hy) x hx).1⟩

def Diagram {I : Type} (r : I → I → Prop) [DecidableRel r] (x y : I) := decide (r x y)

def copyEmbedding {I : Type} {p : I → I → Prop} {q : A → A → Prop} [DecidableRel p] [DecidableRel q]
    {a : I → A} (h : IsCopy (Diagram p) q a) : p ↪r q where
  toFun := a
  inj' := h.1
  map_rel_iff' := by
    intro x y
    have e := h.2 x y
    simpa [Diagram] using e

theorem color_irrel {I : Type} {a b : Fintype I} {r : I → I → Prop} {c d : DecidableRel r} (x : I) :
    @color I a r c x = @color I b r d x := by
  cases Subsingleton.elim a b
  cases Subsingleton.elim c d
  rfl

/-- A small parallel factor with a universal point of unique joint degree
is recovered against an arbitrary competitor under the half-size budget.
The factor and its complement can each have arbitrary internal order. -/
theorem universal_factor {n k : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (hd : SameDeck P.before Q.before k) (deg : degreeProfile P.before=degreeProfile Q.before) (fit : k≤n)
    (half : n/2+2≤k) {S : Set (Fin n)} (cut : matchesCut False False P.before S) (small : S.ncard+1≤k)
    (x : S) (universal : ∀ y : S,y≠x → P.before x.val y.val ∨ P.before y.val x.val)
    (unique : ∀ y : Fin n,color P.before y=color P.before x.val → y=x.val) :
    ∃ T : Set (Fin n),matchesCut False False Q.before T ∧ Nonempty (restrict P.before S ≃r restrict Q.before T) := by
  classical
  let R := portion P S
  let K := portion P Sᶜ
  let o := color R.before x
  let H := Diagram R.before
  have area := ((degree_area R x).2).mpr universal
  change o.1+o.2+1=Fintype.card S at area
  obtain ⟨L,len,live,hit⟩ := component_line_budget K o
  have all (y : Fin n) (ok : eligible o (color P.before y)) (ne : color P.before y≠o) :
      value L (color P.before y)=0 := by
    by_cases ys : y∈S
    · let z : S := ⟨y,ys⟩
      have e := cut_color P cut z
      have bound := (degree_area R z).1
      change (color R.before z).1+(color R.before z).2+1≤Fintype.card S at bound
      rw [←e] at bound
      change (color P.before y).1+(color P.before y).2+1≤Fintype.card S at bound
      obtain ⟨p,q⟩ := ok
      exact False.elim (ne (Prod.ext (by omega) (by omega)))
    · let z : ↥(Sᶜ : Set (Fin n)) := ⟨y,ys⟩
      have e : color P.before y=color K.before z := (cut_color P (clr_compl cut) z).trans (color_irrel z)
      rw [e] at ok ne ⊢
      exact hit z ok ne
  obtain ⟨e,matchDeg⟩ := Separation.degree_alignment P.before Q.before deg
  have matchColor (v) : color Q.before (e v)=color P.before v := Prod.ext (matchDeg v).1 (matchDeg v).2
  have forR (a) (ha : a∈copies H P.before) :=
    all (a x) (eligible_of_embedding (copyEmbedding (mem_copies.mp ha)) x)
  have forQ (a) (ha : a∈copies H Q.before) (ne : color Q.before (a x)≠o) : value L (color Q.before (a x))=0 := by
    have dom : eligible o (color Q.before (a x)) := eligible_of_embedding (copyEmbedding (mem_copies.mp ha)) x
    obtain ⟨z,hz⟩ := e.surjective (a x)
    have eq := hz ▸ matchColor z
    rw [eq] at dom ne ⊢
    exact all _ dom ne
  have clean (a) (ha : a∈marked H P.before x o) : Clean H P.before a := by
    obtain ⟨am,atx⟩ := mem_filter.mp ha
    have ok := mem_copies.mp am
    let g := copyEmbedding ok
    have root : a x=x.val := unique _ (atx.trans (cut_color P cut x).symm)
    have inside (y : S) : a y∈S := by
      by_cases same : y=x
      · simp [same,root]
      by_contra absent
      have no := cut _ x.2 (a y) absent
      rcases universal y same with h|h
      · exact no.1.mp (root ▸ (show P.before (a x) (a y) from g.map_rel_iff.mpr h))
      · exact no.2.mp (root ▸ (show P.before (a y) (a x) from g.map_rel_iff.mpr h))
    let f (v : S) : S := ⟨a v,inside v⟩
    have inj : Function.Injective f := fun _ _ eq => ok.1 (congrArg Subtype.val eq)
    have sur := (Finite.injective_iff_surjective (f:=f)).mp inj
    have covered (z : Fin n) (hz : z∈S) : z∈Set.range a := by
      obtain ⟨y,hy⟩ := sur ⟨z,hz⟩
      exact ⟨y,congrArg Subtype.val hy⟩
    intro j w h
    apply covered
    by_contra absent
    have no := cut _ (inside j) w absent
    exact h.elim no.1.mp no.2.mp
  have budget : Fintype.card S+L.length+1≤k := by
    have total := S.ncard_add_ncard_compl
    rw [Nat.card_fin] at total
    rw [Set.fintypeCard_eq_ncard] at area ⊢
    rw [Set.fintypeCard_eq_ncard] at len
    omega
  have ⟨eq,closed⟩ := marked_component_transfer hd fit H x o L live forR forQ budget clean
  have canonical : (Subtype.val : S → Fin n)∈marked H P.before x o :=
    mem_filter.mpr ⟨mem_copies.mpr ⟨Subtype.val_injective,fun _ _ => rfl⟩,cut_color P cut x⟩
  have pos := card_pos.mpr ⟨_,canonical⟩
  obtain ⟨b,hb⟩ := card_pos.mp (eq ▸ pos)
  let g := copyEmbedding (mem_copies.mp (mem_filter.mp hb).1)
  refine ⟨Set.range b,?_,⟨imageIso g⟩⟩
  rintro _ ⟨i,rfl⟩ w hw
  exact ⟨iff_false_intro fun e => hw (closed b hb i w (.inl e)),iff_false_intro fun e => hw (closed b hb i w (.inr e))⟩

#print axioms universal_factor

end DeckLocal.Seventeen
