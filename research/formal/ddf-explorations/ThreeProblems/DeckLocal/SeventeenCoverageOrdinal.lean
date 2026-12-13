import DeckLocal.SeventeenCoverageChains

/-! A degree-recognizable ordinal end may be removed before reconstructing the
parallel components of the remainder. Only the source is required to decompose. -/

namespace DeckLocal.SeventeenCoverage

open DeckLocal.Components DeckLocal.Deletion
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop}

def ReconstructibleRemainder {A : Type} (r : A → A → Prop) (k : ℕ) : Prop :=
  ChainComponents r ∨ (Nat.card A<2*k ∧ ∀ S : Set A,IsComponent r S → S.ncard≤k)

def OrdinalChainSource {A : Type} (r : A → A → Prop) (k : ℕ) : Prop :=
  ∃ S : Set A,matchesCut True False r S ∧ (∀ x y : S,(∀ z : S,r z y → r z x) ∨ (∀ z : S,r z x → r z y)) ∧
    ReconstructibleRemainder (restrict r Sᶜ) k

theorem ordinal_chain_reconstruct [DecidableRel r] [DecidableRel s] {k : ℕ}
    (counts : CountsThrough k r s) (hom : HomogeneousCounts r s)
    (degree : degreeProfile r=degreeProfile s) (same : Nat.card A=Nat.card B)
    (low : 3≤k) (src : OrdinalChainSource r k) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨S,cut,nested,rem⟩ := src
  have nest (x : S) : DeckLocal.Separation.ComparablePast (restrict r S) x := by
    intro y
    rcases nested x y with l|l
    · exact Or.inl (fun {z} hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,l z (Finset.mem_filter.mp hz).2⟩)
    · exact Or.inr (fun {z} hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,l z (Finset.mem_filter.mp hz).2⟩)
  obtain ⟨T,matched,⟨f⟩⟩ := match_rigid_lower degree cut (fun t dt align =>
    ⟨⟨Equiv.refl S,fun {x y} => DeckLocal.Separation.entry_fixed (Equiv.refl S) align x y (Or.inr (nest y))⟩⟩)
  have left : S.ncard=T.ncard := Nat.card_congr f.toEquiv
  have right : Sᶜ.ncard=Tᶜ.ncard := by rw [Set.ncard_compl,Set.ncard_compl,same,left]
  have cs := strip_common cut matched f counts
  have hs : HomogeneousCounts (restrict r Sᶜ) (restrict s Tᶜ) :=
    (homogeneous_join_iff (restrict r S) True False).mp
      (homogeneous_congr (cutIso cut).symm
        ((cutIso matched).symm.trans (joinCongr True False f.symm (RelIso.refl _))) hom)
  have core : Nonempty (restrict r Sᶜ ≃r restrict s Tᶜ) := by
    rcases rem with chains|⟨half,small⟩
    · exact chain_components_reconstruct cs hs right low chains
    · exact reconstruct_half cs right half small
  exact glue_iso cut matched f core.some

theorem ordinal_either_side [DecidableRel r] [DecidableRel s] {k : ℕ}
    (counts : CountsThrough k r s) (hom : HomogeneousCounts r s)
    (degree : degreeProfile r=degreeProfile s) (same : Nat.card A=Nat.card B)
    (low : 3≤k) (src : OrdinalChainSource r k ∨ OrdinalChainSource (flipRel r) k) :
    Nonempty (r ≃r s) := by
  rcases src with h|h
  · exact ordinal_chain_reconstruct counts hom degree same low h
  · let : DecidableRel (flipRel r) := fun x y => inferInstanceAs (Decidable (r y x))
    let : DecidableRel (flipRel s) := fun x y => inferInstanceAs (Decidable (s y x))
    have dg := (degreeProfile_flip r).trans ((congrArg dualDegreeProfile degree).trans (degreeProfile_flip s).symm)
    obtain ⟨f⟩ := ordinal_chain_reconstruct (counts_flip counts) (homogeneous_flip hom) dg same low h
    exact ⟨relIsoFlip f⟩

/-- A hypothesis solely on the actual source interior rules out every competitor
with the same five invariants and the same directed deck. The chain-component
alternative has no restriction on the number or the lengths of the chains. -/
theorem bounded_ordinal_chains {n m k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (size : n=m+2) (cap : k ≤ m) (low : 3≤k)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k)
    (src : OrdinalChainSource (inner P) k ∨ OrdinalChainSource (flipRel (inner P)) k) :
    Nonempty (P.before ≃r Q.before) := by
  classical
  obtain ⟨U,V,du,dv,⟨a⟩,⟨b⟩,ds⟩ := remove_bounds (m:=m) (k:=k) P Q size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso P a
  let g := innerIso Q b
  have hc := homogeneous_of_histograms P.toCausalSet Q.toCausalSet five.1 five.2.2.1
  have hom := homogeneous_capped_iff.mp (homogeneous_congr a b hc)
  have dp := degree_capped_iff.mp ((degreeProfile_congr a).symm.trans (five.2.2.2.1.trans (degreeProfile_congr b)))
  have whole := counts_congr f.symm g.symm (counts_of_raw_deck (ds k (le_refl _)) cap)
  have sz := (Nat.card_congr f.toEquiv).trans (Nat.card_congr g.toEquiv).symm
  obtain ⟨e⟩ := ordinal_either_side whole (homogeneous_congr f.symm g.symm hom)
    ((degreeProfile_congr f).trans (dp.trans (degreeProfile_congr g).symm)) sz low src
  exact ⟨a.trans ((addBoundsRel_congr (f.symm.trans (e.trans g))).trans b.symm)⟩

#print axioms bounded_ordinal_chains

end
end DeckLocal.SeventeenCoverage

