import DeckFork.ForkAsymmetric
import DeckFork.ForkFiveTrim

/-! The least-point cancellation removes the common-successor assumption
from reconstruction of an oriented, branch-asymmetric extremal base. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped Classical
noncomputable section

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

theorem MiddleFork.trim_tag (F : MiddleFork P) (b : Bool) (x : Fin m) :
    attachTag (trimRel P) (F.trimOrder b) x = attachTag P.before (F.order b) (skip P x) := by
  funext i
  unfold attachTag
  rw [← F.skip_trimOrder b i]
  simp [trimRel]
  exact ⟨fun h => (congrArg (skip P) h).trans (F.skip_trimOrder b i),
    fun h => (skip P).injective (h.trans (F.skip_trimOrder b i).symm)⟩

private def bottomTag : ForkTag := fun _ => (false,true,false)

theorem MiddleFork.trim_tag_count (F : MiddleFork P) (b : Bool) (t : ForkTag) :
    rooted P.before (tagProbe t) (F.order b) = rooted (trimRel P) (tagProbe t) (F.trimOrder b) +
      (if bottomTag = t then 1 else 0) := by
  classical
  let S := univ.filter fun x => attachTag P.before (F.order b) x = t
  let V := univ.filter fun x => attachTag (trimRel P) (F.trimOrder b) x = t
  have mapped : V.map (skip P) = S.erase P.bot := by
    simpa only [S,V,F.trim_tag] using trim_filter P (fun x => attachTag P.before (F.order b) x = t)
  have cnt := congrArg Finset.card mapped
  rw [card_map] at cnt
  rw [rooted_tagProbe,rooted_tagProbe,Fintype.card_subtype,Fintype.card_subtype]
  change (S.card : ℤ) = (V.card : ℤ) + (if bottomTag = t then 1 else 0)
  rw [cnt]
  have mem : P.bot ∈ S ↔ bottomTag = t := by
    change P.bot ∈ S ↔ (fun _ : ForkRoot => (false,true,false)) = t
    simp only [S,mem_filter,mem_univ,true_and,F.bot_tag]
  by_cases yes : bottomTag = t
  · rw [ite_eq_left yes]
    exact_mod_cast (card_erase_add_one (mem.mpr yes)).symm
  · rw [ite_eq_right yes,add_zero,erase_eq_of_notMem (mem.not.mpr yes)]

private abbrev AllFeatures := ForkTag ⊕ Probe (ForkRoot ⊕ Fin 2)

private def observationCost : AllFeatures → ℕ | .inl _ => 1 | .inr _ => 2

private def observation : (i : AllFeatures) → Probe (ForkRoot ⊕ Fin (observationCost i))
  | .inl t => tagProbe t
  | .inr W => W

/-- One orientation aligns every possible two-point test around the marked
three-point fork, as well as all one-point attachment multiplicities. The two
unmarked events may coincide or coincide with any of the marked middle points. -/
theorem observe_two_around_fork (F : MiddleFork P) (G : MiddleFork Q)
    (geometry : DeckLocal.Height.label P.before F.left ≠ DeckLocal.Height.label P.before F.right ∨ CommonUpper F)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) :
    ∃ b : Bool,
      (∀ t, rooted P.before (tagProbe t) (F.order false) = rooted Q.before (tagProbe t) (G.order b)) ∧
      (∀ W : Probe (ForkRoot ⊕ Fin 2), rooted (trimRel P) W (F.trimOrder false) =
        rooted (trimRel Q) W (G.trimOrder b)) := by
  have trimmed := trim_deck P Q deck (by omega)
  obtain ⟨b,same⟩ : ∃ b : Bool, profile (trimRel P) observation (F.trimOrder false) =
      profile (trimRel Q) observation (G.trimOrder b) := by
    rcases geometry with different | common
    · obtain ⟨p,dist⟩ := F.degree_pivot different
      have dx : rooted (trimRel P) (tagProbe p) (F.trimOrder false) ≠
          rooted (trimRel P) (tagProbe p) (F.trimOrder true) := by
        intro eq
        exact dist (by rw [F.trim_tag_count false,F.trim_tag_count true,eq])
      have budget (j : AllFeatures) : Fintype.card ForkRoot + Fintype.card TrimWitness +
          observationCost (Sum.inl p) + observationCost j ≤ k := by
        cases j <;> simp [ForkRoot,TrimWitness,observationCost] <;> omega
      have along := align_marked_pivot trimmed hkm trimMarker F.trim_marker G.trim_marker
        F.trim_weight_pos.ne' observation (Sum.inl p) dx budget
      exact along.elim (fun h => ⟨false,h.1⟩) (fun h => ⟨true,h.1⟩)
    · have budget (i j : AllFeatures) : Fintype.card ForkRoot + Fintype.card FiveWitness +
          observationCost i + observationCost j ≤ k := by
        cases i <;> cases j <;> simp [ForkRoot,FiveWitness,observationCost] <;> omega
      have along := align_marked_profiles trimmed hkm sharedTrimMarker F.trim_shared_marker G.trim_shared_marker
        (F.trim_shared_pos common).ne' observation budget
      exact along.elim (fun h => ⟨false,h.1⟩) (fun h => ⟨true,h.1⟩)
  refine ⟨b,fun t => ?_,fun W => congrFun same (Sum.inr W)⟩
  have eq := congrFun same (Sum.inl t)
  change rooted (trimRel P) (tagProbe t) _ = rooted (trimRel Q) (tagProbe t) _ at eq
  rw [F.trim_tag_count,G.trim_tag_count,eq]

theorem whole_iso {n : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (deck : SameDeck A.before B.before n) : Nonempty (A.before ≃r B.before) := by
  obtain ⟨e,rel⟩ := (DeckLocal.local_transfer_iff deck (le_refl n) (by simp : Fintype.card (Fin n) ≤ n)
    A.before).1 ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl⟩
  exact ⟨⟨Equiv.ofBijective e ⟨e.injective,Finite.injective_iff_surjective.mp e.injective⟩,fun {_ _} => rel _ _⟩⟩

/-- An arbitrary branch-specific table is reconstructed when the branches
have unequal degree pairs or share a proper successor. The mate is arbitrary. -/
theorem reconstruct_oriented_fork (F : MiddleFork P) {T : EdgeTable} (table : OrientedBase F T)
    (geometry : DeckLocal.Height.label P.before F.left ≠ DeckLocal.Height.label P.before F.right ∨ CommonUpper F)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  by_cases full : k = m+1
  · subst k
    exact whole_iso P Q deck
  have hkm : k ≤ m := by omega
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  obtain ⟨b,ones,pairs⟩ := observe_two_around_fork F G geometry deck hkm hk
  have cards (t : ForkTag) : Fintype.card {x // attachTag P.before (F.order false) x = t} =
      Fintype.card {x // attachTag Q.before (G.order b) x = t} := by
    have fullCount := ones t
    rw [rooted_tagProbe,rooted_tagProbe] at fullCount
    exact_mod_cast fullCount
  let E t := Fintype.equivOfCardEq (cards t)
  obtain ⟨g,tags,layers⟩ := refine_tag_alignment F G b (Equiv.ofFiberEquiv E)
    (Equiv.ofFiberEquiv_map E) five.2.2.2.1
  have noP : rooted (trimRel P) (testPair (violates T)) (F.trimOrder false) = 0 := by
    apply (testPair_zero_iff _ _ _).2
    intro x y
    rw [F.trim_tag,F.trim_tag]
    apply decide_eq_false (p := _)
    rintro ⟨nx,ny,edge,wrong⟩
    have one := ((table _ _ ((F.outsideTag_iff _ _).1 nx) ((F.outsideTag_iff _ _).1 ny)).1
      (of_decide_eq_true edge)).2
    simp_all
  have noQ := pairs (testPair (violates T))
  have clipped := (testPair_zero_iff _ _ _).1 (noQ.symm.trans noP)
  apply iso_of_table_constraints F G b g tags layers table _ deck hkn hk
  intro x y nx ny edge
  by_cases bot : x = Q.bot
  · obtain ⟨i,rfl⟩ := g.surjective x
    obtain ⟨j,rfl⟩ := g.surjective y
    have ib : i = P.bot := (layer_bottom_iff i).1 ((layers i).symm.trans ((layer_bottom_iff _).2 bot))
    have ne : j ≠ P.bot := by
      intro eq
      have ij := ib.trans eq.symm
      exact Q.irrefl _ (ij ▸ edge)
    have oldEdge : P.before i j := ib ▸ P.bot_before _ ne
    have mi := (middle_tag_iff F G b (tags i)).not.mp nx
    have mj := (middle_tag_iff F G b (tags j)).not.mp ny
    simpa only [tags] using ((table i j mi mj).1 oldEdge).2
  have yt : y ≠ Q.bot := by
    rintro rfl
    exact Q.asymm (Q.bot_before _ bot) edge
  obtain ⟨i,rfl⟩ := skip_onto Q bot
  obtain ⟨j,rfl⟩ := skip_onto Q yt
  have forbid := clipped i j
  rw [G.trim_tag,G.trim_tag] at forbid
  by_contra bad
  exact (of_decide_eq_false forbid) ⟨(G.outsideTag_iff _ _).2 nx,(G.outsideTag_iff _ _).2 ny,
    decide_eq_true edge,Bool.eq_false_iff.mpr bad⟩

#print axioms reconstruct_oriented_fork
end
end DeckFork
