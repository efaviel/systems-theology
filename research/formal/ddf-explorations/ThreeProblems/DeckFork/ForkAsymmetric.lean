import DeckFork.ForkCommon
import DeckFork.ForkTables

/-! With a shared successor and distinguishable branches, even asymmetric
rectangles of the extremal base are reconstructed from nine vertices. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {n k : ℕ} {P Q : BoundedCausalSet (Fin n)} [DecidableRel P.before] [DecidableRel Q.before]

/-- Unequal degree pairs on the branches give a one-point observation that
orients the fork. No degree value or correspondence is assumed for the mate. -/
theorem MiddleFork.degree_pivot (F : MiddleFork P)
    (ne : DeckLocal.Height.label P.before F.left ≠ DeckLocal.Height.label P.before F.right) :
    ∃ t : ForkTag, rooted P.before (tagProbe t) (F.order false) ≠
      rooted P.before (tagProbe t) (F.order true) := by
  by_contra! same
  have cards (t : ForkTag) : Fintype.card {x // attachTag P.before (F.order false) x = t} =
      Fintype.card {y // attachTag P.before (F.order true) y = t} := by
    have h := same t
    rw [rooted_tagProbe,rooted_tagProbe] at h
    exact_mod_cast h
  let E t := Fintype.equivOfCardEq (cards t)
  let e := Equiv.ofFiberEquiv E
  have tagged (x : Fin n) : attachTag P.before (F.order true) (e x) = attachTag P.before (F.order false) x :=
    Equiv.ofFiberEquiv_map E x
  have count (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
      (eq : ∀ x, q (e x) ↔ p x) : (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
    simpa only [Fintype.card_subtype] using Fintype.card_congr (e.subtypeEquiv (fun x => (eq x).symm))
  apply ne
  exact Prod.ext (count _ _ (fun x => (tag_condition (tagged x) 1).2.2))
    (count _ _ (fun x => (tag_condition (tagged x) 1).2.1))

def tableCost : Option ForkTag → ℕ | none => 2 | some _ => 1

def orientedProbe (T : EdgeTable) : (a : Option ForkTag) → Probe (ForkRoot ⊕ Fin (tableCost a))
  | none => testPair (violates T)
  | some t => tagProbe t

/-- An independently specified table may treat the two branches differently.
The source alone supplies a common proper successor and unequal branch
degrees. Every bounded mate of its native five invariants and nine-deck is
isomorphic, with the same conclusion for every larger card cutoff. -/
theorem reconstruct_asymmetric_table (F : MiddleFork P) {T : EdgeTable} (table : OrientedBase F T)
    (common : CommonUpper F)
    (different : DeckLocal.Height.label P.before F.left ≠ DeckLocal.Height.label P.before F.right)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  obtain ⟨pivot,diff⟩ := F.degree_pivot different
  have ready (j : Option ForkTag) : Fintype.card ForkRoot + Fintype.card CommonWitness +
      tableCost (some pivot) + tableCost j ≤ k := by
    cases j <;> simp [ForkRoot,CommonWitness,tableCost] <;> omega
  have both := align_marked_pivot deck hkn commonMarker F.common_marker G.common_marker
    (F.commonWeight_pos common).ne' (orientedProbe T) (some pivot) diff ready
  obtain ⟨b,same⟩ : ∃ b : Bool, profile P.before (orientedProbe T) (F.order false) =
      profile Q.before (orientedProbe T) (G.order b) := by
    rcases both with h | h
    · exact ⟨false,h.1⟩
    · exact ⟨true,h.1⟩
  have cards (t : ForkTag) : Fintype.card {x // attachTag P.before (F.order false) x = t} =
      Fintype.card {x // attachTag Q.before (G.order b) x = t} := by
    have eq := congrFun same (some t)
    change rooted P.before (tagProbe t) _ = rooted Q.before (tagProbe t) _ at eq
    rw [rooted_tagProbe,rooted_tagProbe] at eq
    exact_mod_cast eq
  let E t := Fintype.equivOfCardEq (cards t)
  obtain ⟨g,tags,layers⟩ := refine_tag_alignment F G b (Equiv.ofFiberEquiv E)
    (Equiv.ofFiberEquiv_map E) five.2.2.2.1
  have noP : rooted P.before (testPair (violates T)) (F.order false) = 0 := by
    apply (testPair_zero_iff _ _ _).2
    intro x y
    apply decide_eq_false (p := _)
    rintro ⟨nx,ny,edge,wrong⟩
    have one := ((table x y ((F.outsideTag_iff false x).1 nx) ((F.outsideTag_iff false y).1 ny)).1
      (of_decide_eq_true edge)).2
    simp_all
  have noQ := congrFun same none
  change rooted P.before (testPair (violates T)) _ = rooted Q.before (testPair (violates T)) _ at noQ
  have rule := (testPair_zero_iff _ _ _).1 (noQ.symm.trans noP)
  apply iso_of_table_constraints F G b g tags layers table _ deck hkn hk
  intro x y nx ny edge
  by_contra bad
  have forbid := rule x y
  exact (of_decide_eq_false forbid) ⟨(G.outsideTag_iff _ _).2 nx,(G.outsideTag_iff _ _).2 ny,
    decide_eq_true edge,Bool.eq_false_iff.mpr bad⟩

#print axioms MiddleFork.degree_pivot
#print axioms reconstruct_asymmetric_table
end
end DeckFork
