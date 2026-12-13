import DeckFork.ForkHubCounts
import DeckFork.ForkTwoPoint

/-! One identifiable lower extremal vertex may have an arbitrary set of
successors. All other extremal comparisons obey the chosen attachment table. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped Classical
noncomputable section

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

def ExceptRow (F : MiddleFork P) (a : Fin (m+1)) (T : EdgeTable) : Prop :=
  ∀ x y, x ≠ a → ¬IsMiddle P.before x → ¬IsMiddle P.before y →
    (P.before x y ↔ permitted (layer P x) (layer P y) ∧
       T (attachTag P.before (F.order false) x) (attachTag P.before (F.order false) y) = true)

private def offRow (A : ForkTag) (T : EdgeTable) (u v : ForkTag) (edge : Bool) : Bool :=
  decide (OutsideTag u ∧ OutsideTag v ∧ u ≠ A ∧ edge = true ∧ T u v = false)

theorem iso_from_exceptional_row (F : MiddleFork P) (G : MiddleFork Q) {T : EdgeTable} (a : Fin (m+1))
    (low : layer P a = .lower)
    (unique : ∀ x, attachTag P.before (F.order false) x = attachTag P.before (F.order false) a ↔ x = a)
    (base : ExceptRow F a T) (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k)
    (b : Bool) (g : Equiv.Perm (Fin (m+1)))
    (tags : ∀ x, attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    (layers : ∀ x,layer Q (g x) = layer P x)
    (pairs : ∀ W : Probe (ForkRoot ⊕ Fin 2), rooted P.before W (F.order false) = rooted Q.before W (G.order b)) :
    Nonempty (P.before ≃r Q.before) := by
  let A := attachTag P.before (F.order false) a
  have uniqueQ (y : Fin (m+1)) : attachTag Q.before (G.order b) y =
      attachTag Q.before (G.order b) (g a) ↔ y = g a := by
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [tags,tags,unique,Equiv.apply_eq_iff_eq]
  have counted (t : ForkTag) :
      (univ.filter fun x => attachTag P.before (F.order false) x = t ∧ P.before a x).card =
      (univ.filter fun y => attachTag Q.before (G.order b) y = t ∧ Q.before (g a) y).card := by
    have aligned := pairs (hubProbe A t)
    have l := rooted_hub_count P.before (F.order false) a t unique
    have r := rooted_hub_count Q.before (G.order b) (g a) t uniqueQ
    rw [tags] at r
    exact_mod_cast l.symm.trans (aligned.trans r)
  obtain ⟨d,bitD⟩ := match_tagged_bit (attachTag P.before (F.order false)) (attachTag Q.before (G.order b))
    (P.before a) (Q.before (g a)) g tags counted
  have nl : ¬IsMiddle P.before a := fun h => by simp [layer_mid a h] at low
  have nq := (middle_tag_iff F G b (tags a)).not.mpr nl
  have lowQ : layer Q (g a) = .lower := (layers a).trans low
  have bitStable (x : Fin (m+1)) (outside : layer P x ≠ .upper) :
      (attachTag Q.before (G.order b) (g x),decide (Q.before (g a) (g x))) =
      (attachTag P.before (F.order false) x,decide (P.before a x)) := by
    apply Prod.ext (tags x)
    apply decide_eq_decide.mpr
    by_cases mid : IsMiddle P.before x
    · obtain ⟨i,id⟩ := (F.member false).1 mid
      have qid := (tag_condition (tags x) i).1.mpr id
      rw [qid,id]
      exact (tag_condition (tags a) i).2.1
    have nqx := (middle_tag_iff F G b (tags x)).not.mpr mid
    by_cases top : layer P x = .top
    · have ptop := (layer_top_iff F x).1 top
      have qtop := (layer_top_iff G _).1 ((layers x).trans top)
      have aNt : a ≠ P.top := fun h => by simpa [low] using (layer_top_iff F a).2 h
      have gNt : g a ≠ Q.top := fun h => by simpa [lowQ] using (layer_top_iff G (g a)).2 h
      rw [qtop,ptop]
      exact iff_of_true (Q.before_top _ gNt) (P.before_top _ aNt)
    · have noP : ¬P.before a x := by
        intro edge
        have h := permitted_of_outside_edge F nl mid edge
        simp [permitted,low,top,outside] at h
      have noQ : ¬Q.before (g a) (g x) := by
        intro edge
        have h := permitted_of_outside_edge G nq nqx edge
        simp [permitted,layers,low,top,outside] at h
      exact iff_of_false noQ noP
  obtain ⟨h,level,tagbit⟩ := align_last_fiber
    (u := fun x => (attachTag P.before (F.order false) x,decide (P.before a x)))
    (v := fun y => (attachTag Q.before (G.order b) y,decide (Q.before (g a) y)))
    ForkLayer.upper g d layers bitD bitStable
  have tag (x : Fin (m+1)) : attachTag Q.before (G.order b) (h x) = attachTag P.before (F.order false) x :=
    congrArg Prod.fst (tagbit x)
  have bit (x : Fin (m+1)) : Q.before (g a) (h x) ↔ P.before a x :=
    decide_eq_decide.mp (congrArg Prod.snd (tagbit x))
  have pin : h a = g a := (uniqueQ _).1 ((tag a).trans (tags a).symm)
  have clear : rooted P.before (testPair (offRow A T)) (F.order false) = 0 := by
    apply (testPair_zero_iff _ _ _).2
    intro x y
    apply decide_eq_false (p := _)
    rintro ⟨nx,ny,off,edge,wrong⟩
    have inh := ((base x y (fun eq => off (eq ▸ rfl)) ((F.outsideTag_iff _ _).1 nx)
      ((F.outsideTag_iff _ _).1 ny)).1 (of_decide_eq_true edge)).2
    simp_all
  have rule := (testPair_zero_iff _ _ _).1 ((pairs (testPair (offRow A T))).symm.trans clear)
  apply iso_of_outside_inclusion F G h tag _ deck hkn hk
  intro x y nx ny edge
  by_cases xa : x = a
  · subst x
    rw [pin] at edge
    exact (bit y).1 edge
  have nq1 := (middle_tag_iff F G b (tag x)).not.mpr nx
  have nq2 := (middle_tag_iff F G b (tag y)).not.mpr ny
  have permit : permitted (layer P x) (layer P y) := by
    simpa only [level] using permitted_of_outside_edge G nq1 nq2 edge
  apply (base x y xa nx ny).2
  refine ⟨permit,?_⟩
  by_contra bad
  apply (of_decide_eq_false (rule (h x) (h y)))
  refine ⟨(G.outsideTag_iff _ _).2 nq1,(G.outsideTag_iff _ _).2 nq2,?_,decide_eq_true edge,?_⟩
  · exact fun eq => xa ((unique x).1 ((tag x).symm.trans eq))
  · simpa only [tag] using (Bool.eq_false_iff.mpr bad)

/-- Across any number of outer vertices, an entire distinguished row may
break into arbitrary subsets inside all the attachment classes at once.
The source identifies this vertex by a singleton fork attachment type.
Nothing about the competitor's geometry or distinguished row is assumed. -/
theorem reconstruct_one_exceptional_row (F : MiddleFork P) {T : EdgeTable} (a : Fin (m+1))
    (low : layer P a = .lower)
    (unique : ∀ x, attachTag P.before (F.order false) x = attachTag P.before (F.order false) a ↔ x = a)
    (base : ExceptRow F a T)
    (geometry : DeckLocal.Height.label P.before F.left ≠ DeckLocal.Height.label P.before F.right ∨ CommonUpper F)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  by_cases full : k = m+1
  · subst k
    exact whole_iso P Q deck
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  obtain ⟨b,g,tags,layers,pairs⟩ := full_pair_statistics F G geometry deck (by omega) hk five
  exact iso_from_exceptional_row F G a low unique base deck hkn hk b g tags layers pairs

#print axioms reconstruct_one_exceptional_row
end
end DeckFork
