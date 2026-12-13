import DeckLocal.SeventeenDisconnectedLines
import DeckLocal.SeventeenDisconnectedHost
import Mathlib.Order.Interval.Finset.Fin

/-! An affine isolating polynomial for a saturated vertex, with its degree
bounded by the size of the competing component. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

variable {A : Type} [Fintype A]

def eligible (o z : Color) := o.1≤z.1 ∧ o.2≤z.2

def offset (o z : Color) : Color := (z.1-o.1,z.2-o.2)

private theorem order_on_ray {p q : Color} (eq : direction 0 p=direction 0 q) :
    (p.1≤q.1 ∧ p.2≤q.2) ∨ (q.1≤p.1 ∧ q.2≤p.2) := by
  have prod : p.1*q.2=q.1*p.2 := by
    by_cases y : p.2=0 <;> by_cases z : q.2=0
    · simp [y,z]
    · simp [direction,y,z] at eq
    · simp [direction,y,z] at eq
    · simp [direction,y,z] at eq
      exact_mod_cast (div_eq_div_iff (by exact_mod_cast y : (p.2:ℚ)≠0)
        (by exact_mod_cast z : (q.2:ℚ)≠0)).mp eq
  have bad {a b c d : ℕ} (ac : a<c) (db : d<b) : a*d<c*b :=
    (Nat.mul_le_mul_left a db.le).trans_lt (Nat.mul_lt_mul_of_pos_right ac (by omega))
  by_cases a : p.1<q.1
  · exact Or.inl ⟨a.le,le_of_not_gt (fun h => (bad a h).ne prod)⟩
  by_cases b : q.1<p.1
  · exact Or.inr ⟨b.le,le_of_not_gt (fun h => (bad b h).ne prod.symm)⟩
  rcases le_total p.2 q.2 with h|h <;> omega

private theorem out_desc (P : CausalSet A) [DecidableRel P.before] {x y : A} (xy : P.before x y) :
    outDeg P.before y<outDeg P.before x := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun w hw => mem_filter.mpr ⟨mem_univ _,P.trans xy (mem_filter.mp hw).2⟩,?_⟩
  intro e
  have h : y∈univ.filter (P.before y) := e ▸ mem_filter.mpr ⟨mem_univ _,xy⟩
  exact P.irrefl y (mem_filter.mp h).2

private theorem rank_bounds (P : CausalSet A) [DecidableRel P.before] :
    ∃ e : A ≃ Fin (Fintype.card A),∀ x,inDeg P.before x≤(e x).val ∧
      outDeg P.before x+(e x).val+1≤Fintype.card A := by
  classical
  obtain ⟨r,inc,_,⟨e⟩⟩ := exists_upperTriangular_iso rfl P
  refine ⟨e.toEquiv,?_⟩
  intro x
  have sub : (univ.filter (fun y => P.before y x)).map e.toEquiv.toEmbedding ⊆ Iio (e x) := by
    rintro _ hy
    obtain ⟨y,ym,rfl⟩ := mem_map.mp hy
    exact mem_Iio.mpr (inc _ _ (e.map_rel_iff.mpr (mem_filter.mp ym).2))
  have sup : (univ.filter (P.before x)).map e.toEquiv.toEmbedding ⊆ Ioi (e x) := by
    rintro _ hy
    obtain ⟨y,ym,rfl⟩ := mem_map.mp hy
    exact mem_Ioi.mpr (inc _ _ (e.map_rel_iff.mpr (mem_filter.mp ym).2))
  have a := card_le_card sub
  have b := card_le_card sup
  simp only [card_map,Fin.card_Iio,Fin.card_Ioi] at a b
  have c := (e x).isLt
  exact ⟨a,by change (univ.filter (P.before x)).card+(e x).val+1≤Fintype.card A; omega⟩

noncomputable def candidates (P : CausalSet A) [DecidableRel P.before] (o : Color) : Finset A := by
  classical exact univ.filter fun x => eligible o (color P.before x) ∧ color P.before x≠o

private theorem candidates_bound (P : CausalSet A) [DecidableRel P.before] (o : Color) :
    (candidates P o).card≤Fintype.card A-o.1-o.2 := by
  classical
  obtain ⟨e,rank⟩ := rank_bounds P
  let pos (x : A) := (e x).val
  have inj : Function.Injective pos := Fin.val_injective.comp e.injective
  have sub : (candidates P o).image pos ⊆ Ico o.2 (Fintype.card A-o.1) := by
    intro _ hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨_,⟨a,b⟩,_⟩ := mem_filter.mp hx
    change o.1≤outDeg P.before x at a
    change o.2 ≤ inDeg P.before x at b
    have ⟨lo,hi⟩ := rank x
    exact mem_Ico.mpr ⟨b.trans lo,by dsimp [pos]; omega⟩
  simpa [card_image_of_injective _ inj,Nat.card_Ico] using card_le_card sub

private theorem ray_bound (P : CausalSet A) [DecidableRel P.before] (o : Color) (c : Option ℚ) :
    (group ((candidates P o).image (fun x => offset o (color P.before x))) (direction 0) c).card ≤
      (Fintype.card A-o.1-o.2)/2 := by
  classical
  let X := candidates P o
  let f (x : A) := offset o (color P.before x)
  let G := group (X.image f) (direction 0) c
  let Y := X.filter fun x => direction 0 (f x)=c
  have ofG {p : Color} (hp : p∈G) : ∃ x∈Y,f x=p := by
    obtain ⟨hs,hd⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact ⟨x,mem_filter.mpr ⟨hx,hd⟩,rfl⟩
  have pop : G.card≤Y.card := (card_le_card (show G⊆Y.image f from fun _ h => mem_image.mpr (ofG h))).trans card_image_le
  have sums (x) (hx : x∈Y) : o.1+(f x).1=(color P.before x).1 ∧ o.2+(f x).2=(color P.before x).2 := by
    obtain ⟨_,⟨a,b⟩,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    dsimp [f,offset]
    omega
  have apart {x y} (hx : x∈Y) (hy : y∈Y) : ¬P.before x y := by
    intro xy
    have up := out_desc P xy
    have down := out_desc (reversePoset P) (show (reversePoset P).before y x from xy)
    change (color P.before y).1<(color P.before x).1 at up
    change (color P.before x).2<(color P.before y).2 at down
    have ⟨a,b⟩ := sums x hx
    have ⟨d,e⟩ := sums y hy
    rcases order_on_ray ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) with h|h <;> omega
  let total (p : Color) := p.1+p.2
  have range (p : Color) (hp : p∈G) :
      total p ∈ Icc 1 (Fintype.card A-G.card-o.1-o.2) := by
    obtain ⟨x,hx,rfl⟩ := ofG hp
    have ⟨a,b⟩ := sums x hx
    have bad := (mem_filter.mp (mem_filter.mp hx).1).2.2
    have pos : 0<total (f x) := by
      by_contra! h
      dsimp [total] at h
      exact bad (Prod.ext (by omega) (by omega))
    let U := univ.filter (P.before x)
    let D := univ.filter (fun z => P.before z x)
    have du : Disjoint D U := disjoint_left.mpr (fun y hy uy => P.asymm (mem_filter.mp uy).2 (mem_filter.mp hy).2)
    have dy : Disjoint D Y := disjoint_left.mpr (fun y hy yy => apart yy hx (mem_filter.mp hy).2)
    have uy : Disjoint U Y := disjoint_left.mpr (fun y hy yy => apart hx yy (mem_filter.mp hy).2)
    have card := card_le_univ ((D∪U)∪Y)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dy,uy⟩),card_union_of_disjoint du] at card
    change (color P.before x).2+(color P.before x).1+Y.card≤Fintype.card A at card
    exact mem_Icc.mpr ⟨pos,by dsimp [total]; omega⟩
  have inj : Set.InjOn total ↑G := by
    intro p hp q hq eq
    have h := order_on_ray ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    change p.1+p.2=q.1+q.2 at eq
    rcases h with ⟨a,b⟩|⟨a,b⟩ <;> exact Prod.ext (by omega) (by omega)
  have sub : G.image total ⊆ Icc 1 (Fintype.card A-G.card-o.1-o.2) := by
    intro _ hit
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hit
    exact range z hz
  have cnt := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Icc] at cnt
  change G.card≤(Fintype.card A-o.1-o.2)/2
  omega

/-- Among the degree pairs of an M-vertex strict order, actual points weakly
above o in both coordinates can be separated from o within half their
remaining size. The point o need not occur in the order. -/
theorem component_line_budget (P : CausalSet A) [DecidableRel P.before] (o : Color) :
    ∃ L : List Line,L.length≤(Fintype.card A-o.1-o.2+1)/2 ∧ value L o≠0 ∧
      ∀ x,eligible o (color P.before x) → color P.before x≠o → value L (color P.before x)=0 := by
  classical
  let S := (candidates P o).image fun x => offset o (color P.before x)
  let d := (Fintype.card A-o.1-o.2+1)/2
  have zero : (0,0)∉S := by
    intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    obtain ⟨_,⟨a,b⟩,ne⟩ := mem_filter.mp hx
    have u := congrArg Prod.fst eq
    have v := congrArg Prod.snd eq
    change (color P.before x).1-o.1=0 at u
    change (color P.before x).2-o.2=0 at v
    exact ne (Prod.ext (by omega) (by omega))
  have bound := candidates_bound P o
  have total : S.card≤2*d := by
    have h : S.card≤(candidates P o).card := card_image_le
    dsimp [d]
    omega
  obtain ⟨L,le,live,clear⟩ := line_cover S 0 d zero total (fun q => (ray_bound P o q).trans (by dsimp [d]; omega))
  let move (f : Line) : Line := ⟨f.c-f.a*o.1-f.b*o.2,f.a,f.b⟩
  have step (f : Line) {x : Color} (ok : eligible o x) : (move f).eval x=f.eval (offset o x) := by
    simp only [move,Line.eval,offset,Nat.cast_sub ok.1,Nat.cast_sub ok.2]
    ring
  have whole {x : Color} (h : eligible o x) : value (L.map move) x=value L (offset o x) := by
    simp [value,List.map_map,Function.comp_def,step _ h]
  refine ⟨L.map move,by simpa using le,?_,?_⟩
  · simpa [whole (x:=o) ⟨le_refl _,le_refl _⟩,offset] using live
  · intro x e ne
    rw [whole e]
    exact clear _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,e,ne⟩,rfl⟩)

#print axioms component_line_budget

end DeckLocal.Seventeen
