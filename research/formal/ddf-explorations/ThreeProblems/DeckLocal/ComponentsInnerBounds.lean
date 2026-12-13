import DeckLocal.ComponentsMinimum

/-! A pair attaining the minimum cannot already have a bounded interior. -/

namespace DeckLocal.Components

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

private theorem universal_degree {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (irrefl : ∀ x,¬r x x) (x : Fin n) :
    (∀ y,y≠x → r x y) ↔ outDeg r x=n-1 := by
  classical
  let E := univ.filter fun y => r x y
  let U := (univ : Finset (Fin n)).erase x
  have sub : E ⊆ U := by
    intro y hy
    exact mem_erase.mpr ⟨fun eq => irrefl x (eq ▸ (mem_filter.mp hy).2),mem_univ _⟩
  have amount : U.card=n-1 := by simp [U]
  change _ ↔ E.card=n-1
  constructor
  · intro h
    have eq := Subset.antisymm sub (fun y hy => mem_filter.mpr ⟨mem_univ _,h y (mem_erase.mp hy).1⟩)
    rw [eq,amount]
  · intro h y ne
    have eq := eq_of_subset_of_card_le sub (amount.trans h.symm).le
    exact (mem_filter.mp (show y∈E from eq ▸ (mem_erase.mpr ⟨ne,mem_univ _⟩ : y∈U))).2

/-- If both universal end points exist inside one interior, they are
recognized from the degree profile in the other. The interiors themselves
then supply a causal collision two points smaller. -/
theorem no_bounded_interior_at_minimum {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before) :
    ¬∃ u v : {x | IsInterior A x}, (∀ i,i≠u → inner A u i) ∧ (∀ i,i≠v → inner A i v) := by
  classical
  rintro ⟨u,v,lo,hi⟩
  have lb := (le_max_right 8 (k+3)).trans (connected_five_invariant_causal_deck_linear_bounds.1 k).1
  have sn : n=(n-2)+2 := by omega
  obtain ⟨P,Q,dP,dQ,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds A B sn decks
  let f := innerIso A a
  let g := innerIso B b
  obtain ⟨hh,dd,ii,_,ne,_,_⟩ := actual_interior_full A B sn (by omega) five decks different
  have hom := Deletion.homogeneous_congr f g hh
  have deg := (degreeProfile_congr f).symm.trans (dd.trans (degreeProfile_congr g))
  have ints (j) := (intervalAbundance_congr f j).symm.trans ((ii j).trans (intervalAbundance_congr g j))
  have pmin (j) (nj : j≠f u) : P.before (f u) j := by
    obtain ⟨z,rfl⟩ := f.surjective j
    exact f.map_rel_iff.mpr (lo z (fun h => nj (congrArg f h)))
  have pmax (j) (nj : j≠f v) : P.before j (f v) := by
    obtain ⟨z,rfl⟩ := f.surjective j
    exact f.map_rel_iff.mpr (hi z (fun h => nj (congrArg f h)))
  obtain ⟨e,align⟩ := Separation.degree_alignment P.before Q.before deg
  have qmin := (universal_degree Q.before Q.irrefl (e (f u))).mpr
    ((align (f u)).1.trans ((universal_degree P.before P.irrefl (f u)).mp pmin))
  have qmax := (universal_degree (flipRel Q.before) Q.irrefl (e (f v))).mpr
    ((align (f v)).2.trans ((universal_degree (flipRel P.before) P.irrefl (f v)).mp pmax))
  let X : BoundedCausalSet (Fin (n-2)) := ⟨P,f u,f v,pmin,pmax⟩
  let Y : BoundedCausalSet (Fin (n-2)) := ⟨Q,e (f u),e (f v),qmin,qmax⟩
  have hist := Deletion.homogeneous_histograms P Q hom
  have smaller : n-2∈CollisionSizes k := ⟨X,Y,dP,dQ,
    ⟨fun j => (hist j).1,ints,fun j => (hist j).2,deg,sameDeck_three_preserves_subposet3Count _ _ (ds 3 hk)⟩,
    fun j => ds j (by omega),fun h => ne (IsoOrDual.trans (IsoOrDual.trans (.inl ⟨f⟩) h) (.inl ⟨g.symm⟩))⟩
  have le := Nat.sInf_le smaller
  omega

#print axioms no_bounded_interior_at_minimum

end DeckLocal.Components
