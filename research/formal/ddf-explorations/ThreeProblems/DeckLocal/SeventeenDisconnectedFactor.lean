import DeckLocal.SeventeenDisconnectedHost
import DeckLocal.ComponentsMinimumDegree

/-! An isolated comparison as a common two-point parallel factor. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

variable {A B : Type} [Fintype A] [Fintype B]

theorem leaf_map {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (leaf : LeafEdge r) : LeafEdge s := by
  obtain ⟨x,y,xy,hx,hy⟩ := leaf
  have col (v) : color r v=color s (e v) := Prod.ext (outDeg_congr e _) (inDeg_congr e _)
  exact ⟨e x,e y,e.map_rel_iff.mpr xy,(col x).symm.trans hx,(col y).symm.trans hy⟩

def pairRel (b c : Bool) : Prop := b=false ∧ c=true

theorem factor_of_leaf (P : CausalSet A) [DecidableRel P.before] (leaf : LeafEdge P.before) :
    ∃ S : Set A,S.Nonempty ∧ matchesCut False False P.before S ∧ Nonempty (pairRel ≃r restrict P.before S) := by
  classical
  obtain ⟨x,y,xy,cl,cu⟩ := leaf
  have ne : x≠y := fun e => P.irrefl x (e ▸ xy)
  have noIn (z) : ¬P.before z x := by
    intro h
    have hp := degree_in_pos h
    rw [cl] at hp
    exact (Nat.lt_irrefl 0) hp
  have noOut (z) : ¬P.before y z := by
    intro h
    have hp := degree_out_pos h
    rw [cu] at hp
    exact (Nat.lt_irrefl 0) hp
  have upper (z) (h : P.before x z) : z=y := unique_above h xy (congrArg Prod.fst cl)
  have lower (z) (h : P.before z y) : z=x := unique_above (r:=flipRel P.before) h xy (congrArg Prod.snd cu)
  let S : Set A := {x,y}
  have mx : x∈S := by simp [S]
  have my : y∈S := by simp [S]
  have cases (z : A) (hz : z∈S) : z=x ∨ z=y := by simpa [S] using hz
  refine ⟨S,⟨x,mx⟩,?_,?_⟩
  · intro z hz w hw
    rcases cases z hz with rfl|rfl
    · exact ⟨iff_false_intro (fun h => hw (upper w h ▸ my)),iff_false_intro (noIn w)⟩
    · exact ⟨iff_false_intro (noOut w),iff_false_intro (fun h => hw (lower w h ▸ mx))⟩
  · let f : Bool → S := fun b => if b then ⟨y,my⟩ else ⟨x,mx⟩
    have inj : Function.Injective f := by
      intro a b h
      have hv := congrArg Subtype.val h
      cases a <;> cases b <;> simp_all [f]
    have sur : Function.Surjective f := by
      intro z
      rcases cases _ z.2 with eq|eq
      · exact ⟨false,Subtype.ext eq.symm⟩
      · exact ⟨true,Subtype.ext eq.symm⟩
    refine ⟨⟨Equiv.ofBijective f ⟨inj,sur⟩,?_⟩⟩
    change ∀ {i j}, P.before (f i).val (f j).val ↔ pairRel i j
    intro i j
    cases i <;> cases j <;> simp [f,pairRel,xy,P.irrefl,P.asymm xy]

private theorem leaf_of_pair_cut (P : CausalSet A) [DecidableRel P.before] {x y : A} (xy : P.before x y)
    (cut : matchesCut False False P.before {x,y}) : LeafEdge P.before := by
  classical
  have ne : x≠y := fun e => P.irrefl x (e ▸ xy)
  have out (z) : P.before x z ↔ z=y := by
    by_cases a : z=x
    · simp [a,P.irrefl,ne]
    by_cases b : z=y
    · simp [b,xy]
    · exact iff_of_false (cut x (by simp) z (by simp [a,b])).1.mp b
  have inn (z) : P.before z y ↔ z=x := by
    by_cases a : z=x
    · simp [a,xy]
    by_cases b : z=y
    · simp [b,P.irrefl,ne.symm]
    · exact iff_of_false (cut y (by simp) z (by simp [a,b])).2.mp a
  have one (v : A) : (univ.filter (fun z => z=v)).card=1 := card_eq_one.mpr ⟨v,by ext z; simp⟩
  have c : outDeg P.before x=1 := by simpa only [outDeg,out] using one y
  have d : inDeg P.before y=1 := by simpa only [inDeg,inn] using one x
  have zeroY := maximal_neighbor P xy c
  have zeroX := maximal_neighbor (reversePoset P) (show (reversePoset P).before y x from xy) d
  exact ⟨x,y,xy,Prod.ext c zeroX,Prod.ext zeroY d⟩

theorem leaf_of_two_point_factor (P : CausalSet A) [DecidableRel P.before]
    (noiso : ∀ x,¬Isolated P.before x) {S : Set A} (size : S.ncard=2)
    (cut : matchesCut False False P.before S) : LeafEdge P.before := by
  classical
  obtain ⟨x,y,ne,rfl⟩ := Set.ncard_eq_two.mp size
  by_cases xy : P.before x y
  · exact leaf_of_pair_cut P xy cut
  by_cases yx : P.before y x
  · exact leaf_of_pair_cut P yx (by simpa only [Set.pair_comm y x] using cut)
  apply False.elim (noiso x ?_)
  intro z
  by_cases xz : z=x
  · simp [xz,P.irrefl]
  by_cases yz : z=y
  · simp [yz,xy,yx]
  exact ⟨(cut x (by simp) z (by simp [xz,yz])).1.mp,(cut x (by simp) z (by simp [xz,yz])).2.mp⟩

#print axioms factor_of_leaf
#print axioms leaf_of_two_point_factor

end DeckLocal.Seventeen
