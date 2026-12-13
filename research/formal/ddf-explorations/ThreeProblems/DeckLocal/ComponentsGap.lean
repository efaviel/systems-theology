import DeckLocal.DeletionEndpoint

/-! A minimal disconnected collision cannot occur at the first two possible sizes. -/

namespace DeckLocal.Components

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open DDF.Explorations.ThreeProblems.DeckAll.Ordinary
open scoped Classical

variable {A : Type}

def Isolated (r : A → A → Prop) (x : A) := ∀ y, ¬r x y ∧ ¬r y x

theorem zero_iff_isolated [Fintype A] (r : A → A → Prop) [DecidableRel r] (x : A) :
    outDeg r x=0 ∧ inDeg r x=0 ↔ Isolated r x := by
  have zero (p : A → Prop) [DecidablePred p] : (univ.filter p).card=0 ↔ ∀ y,¬p y := by
    rw [card_eq_zero,filter_eq_empty_iff]
    simp
  change ((univ.filter fun y => r x y).card=0 ∧ (univ.filter fun y => r y x).card=0) ↔ _
  rw [zero,zero]
  exact ⟨fun h y => ⟨h.1 y,h.2 y⟩,fun h => ⟨fun y => (h y).1,fun y => (h y).2⟩⟩

theorem isolated_cut {r : A → A → Prop} {x : A} (h : Isolated r x) :
    matchesCut False False r {x} := by
  intro u hu y _
  have eq : u=x := hu
  subst u
  exact ⟨iff_false_intro (h y).1,iff_false_intro (h y).2⟩

private theorem some_isolated {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+2)))
    [DecidableRel P.before] [DecidableRel Q.before] (decks : SameDeck P.before Q.before k)
    (ne : ¬IsoOrDual P.before Q.before) (apart : ¬Connected P.before) : ∃ x,Isolated P.before x := by
  classical
  have large : ∃ S : Set (Fin (k+2)), IsComponent P.before S ∧ k<S.ncard := by
    by_contra! no
    exact ne (.inl (iso_of_half_components decks (by omega) (by omega) no))
  obtain ⟨S,part,big⟩ := large
  have proper : S≠Set.univ := by
    rintro rfl
    exact apart (connected_iso (show restrict P.before Set.univ ≃r P.before from
      ⟨Equiv.Set.univ _,Iff.rfl⟩) part.1)
  have lt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr proper)
  simp only [Set.ncard_univ,Nat.card_fin] at lt
  have one : Sᶜ.ncard=1 := by rw [Set.ncard_compl,Nat.card_fin]; omega
  obtain ⟨x,eq⟩ := Set.ncard_eq_one.mp one
  have xout : x∉S := show x∈Sᶜ from eq ▸ Set.mem_singleton x
  refine ⟨x,fun y => ?_⟩
  by_cases inside : y∈S
  · exact ⟨(part.2 y inside x xout).2.mp,(part.2 y inside x xout).1.mp⟩
  · have yx : y=x := Set.mem_singleton_iff.mp (eq ▸ (inside : y∈Sᶜ))
    subst y
    exact ⟨P.irrefl x,P.irrefl x⟩

private def numberRest {k : ℕ} (P : CausalSet (Fin (k+2))) {S : Set (Fin (k+2))}
    (a : Fin (k+1) ≃ S) : CausalSet (Fin (k+1)) where
  before i j := P.before (a i).val (a j).val
  irrefl _ := P.irrefl _
  trans h g := P.trans h g
  finiteDiamond _ _ := Set.toFinite _

private theorem stripped_mates {k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin (k+2)))
    [DecidableRel P.before] [DecidableRel Q.before] (decks : SameDeck P.before Q.before k)
    (degrees : degreeProfile P.before=degreeProfile Q.before) (ne : ¬IsoOrDual P.before Q.before)
    (apart : ¬Connected P.before) :
    ∃ X Y : CausalSet (Fin (k+1)), SameDeletionDeck X Y ∧ ¬IsoOrDual X.before Y.before := by
  classical
  obtain ⟨x,hx⟩ := some_isolated hk P Q decks ne apart
  obtain ⟨f,labels⟩ := Separation.degree_alignment P.before Q.before degrees
  let y := f x
  have z := (zero_iff_isolated _ _).mpr hx
  have hy : Isolated Q.before y := (zero_iff_isolated _ _).mp
    ⟨(labels x).1.trans z.1,(labels x).2.trans z.2⟩
  let S : Set (Fin (k+2)) := {x}
  let T : Set (Fin (k+2)) := {y}
  have sf : matchesCut False False P.before S := isolated_cut hx
  have tf : matchesCut False False Q.before T := isolated_cut hy
  let a : restrict P.before S ≃r restrict Q.before T := by
    refine ⟨f.subtypeEquiv (fun z => by simp [S,T,y]),?_⟩
    intro i j
    have same : i=j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    exact iff_of_false (Q.irrefl _) (P.irrefl _)
  let enumerate (v : Fin (k+2)) : Fin (k+1) ≃ ↥(({v} : Set (Fin (k+2)))ᶜ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Set.fintypeCard_eq_ncard,Set.ncard_compl]; simp)
  let X := numberRest P (enumerate x)
  let Y := numberRest Q (enumerate y)
  let eX : X.before ≃r restrict P.before Sᶜ := ⟨enumerate x,Iff.rfl⟩
  let eY : Y.before ≃r restrict Q.before Tᶜ := ⟨enumerate y,Iff.rfl⟩
  have counts := counts_congr eX.symm eY.symm (strip_common sf tf a (counts_of_raw_deck decks (by omega)))
  refine ⟨X,Y,(Deletion.deletionDeck_iff X Y).mp (raw_deck_of_counts counts (le_refl _)),?_⟩
  intro sides
  rcases sides with hi|hi
  · obtain ⟨iso⟩ := hi
    exact ne (.inl (glue_iso sf tf a (eX.symm.trans (iso.trans eY))))
  · obtain ⟨iso⟩ := hi
    have rev : matchesCut False False (flipRel Q.before) T := fun u hu v hv => ⟨(tf u hu v hv).2,(tf u hu v hv).1⟩
    let ar : restrict P.before S ≃r restrict (flipRel Q.before) T := by
      refine ⟨a.toEquiv,?_⟩
      intro i j
      have same : i=j := Subtype.ext (i.property.trans j.property.symm)
      subst j
      exact iff_of_false (Q.irrefl _) (P.irrefl _)
    exact ne (.inr (glue_iso sf rev ar (eX.symm.trans (iso.trans (relIsoFlip eY)))))

/-- A k+4-event collision is connected at that size or already yields a
nondual, ordinary vertex-deck witness one size lower. -/
theorem near_endpoint_alternative {k : ℕ} (hk : 3 ≤ k) (h : k+4∈CollisionSizes k) :
    (∃ X Y : CausalSet (Fin (k+1)), SameDeletionDeck X Y ∧ ¬IsoOrDual X.before Y.before) ∨
      k+4∈ConnectedCollisionSizes k := by
  classical
  obtain ⟨A,B,dA,dB,five,decks,ne⟩ := h
  by_cases con : InteriorConnected A ∧ InteriorConnected B
  · exact Or.inr ⟨A,B,dA,dB,five,decks,ne,con⟩
  obtain ⟨P,Q,dP,dQ,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds (m:=k+2) (k:=k) A B rfl
    (fun j hj => decks ⟨j,by omega⟩)
  have deg := Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans
    (five.2.2.2.1.trans (degreeProfile_congr b)))
  have nd : ¬IsoOrDual P.before Q.before := fun eq =>
    ne (IsoOrDual.trans (IsoOrDual.trans (.inl ⟨a⟩) (addBoundsRel_isoOrDual eq)) (.inl ⟨b.symm⟩))
  have ds' := ds k (le_refl _)
  by_cases first : Connected P.before
  · have second : ¬Connected Q.before := fun cq => con ⟨interiorConnected_of_inner A
      (connected_iso (innerIso A a).symm first),interiorConnected_of_inner B (connected_iso (innerIso B b).symm cq)⟩
    exact Or.inl (stripped_mates hk Q P
      (Deletion.sameDeck_of_induced (Deletion.induced_of_sameDeck ds').symm) deg.symm (fun eq => nd eq.symm) second)
  · exact Or.inl (stripped_mates hk P Q ds' deg nd first)

/-- The two minima agree throughout the first two admissible sizes. -/
theorem equal_minima_near_endpoint {k : ℕ} (hk : 3 ≤ k) (short : sInf (CollisionSizes k) ≤ k+4) :
    sInf (CollisionSizes k)=sInf (ConnectedCollisionSizes k) := by
  have h := connected_five_invariant_causal_deck_linear_bounds.1 k
  have lb := (le_max_right 8 (k+3)).trans h.1
  by_cases low : sInf (CollisionSizes k)=k+3
  · exact low.trans ((Deletion.endpoint_minima hk).2.mpr ((Deletion.endpoint_minima hk).1.mp low)).symm
  have eq : sInf (CollisionSizes k)=k+4 := by omega
  have nonempty : (CollisionSizes k).Nonempty := ⟨2*k+2,connected_five_invariant_causal_deck_linear_bounds.2.2.2.1 k hk⟩
  have mem : k+4∈CollisionSizes k := eq ▸ Nat.sInf_mem nonempty
  rcases near_endpoint_alternative hk mem with ordinary|con
  · exact (low ((Deletion.endpoint_minima hk).1.mpr ordinary)).elim
  · exact Nat.le_antisymm h.2.1 ((Nat.sInf_le con).trans_eq eq.symm)

theorem first_possible_strict_gap {k : ℕ} (hk : 3 ≤ k)
    (strict : sInf (CollisionSizes k)<sInf (ConnectedCollisionSizes k)) :
    k+5 ≤ sInf (CollisionSizes k) ∧ k+6 ≤ sInf (ConnectedCollisionSizes k) := by
  have no : ¬sInf (CollisionSizes k) ≤ k+4 := fun h =>
    strict.ne (equal_minima_near_endpoint hk h)
  omega

#print axioms near_endpoint_alternative
#print axioms first_possible_strict_gap

end DeckLocal.Components
