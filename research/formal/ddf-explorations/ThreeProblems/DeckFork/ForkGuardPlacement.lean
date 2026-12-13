import DeckFork.ForkGuard
import DeckFork.ForkHub

/-! Reconstruction from a two-point observation that distinguishes the two
proper branch futures, even when both ordinary degree pairs coincide. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

/-- The observed pair may have any pattern. Its first event lies strictly
above the first leaf and outside the future of the second leaf. -/
def FuturePivot (F : MiddleFork P) : Prop := ∃ V : Probe (ForkRoot ⊕ Fin 2),
  rooted (trimRel P) (requireExclusive V) (F.trimOrder false) ≠
    rooted (trimRel P) (requireExclusive V) (F.trimOrder true)

private theorem guard_alignment (F : MiddleFork P) (G : MiddleFork Q)
    (same : outDeg P.before F.left = outDeg P.before F.right) (pivot : FuturePivot F)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) :
    ∃ b : Bool, ∀ W : Probe (ForkRoot ⊕ Fin 2), rooted (trimRel P) W (F.trimOrder false) =
      rooted (trimRel Q) W (G.trimOrder b) := by
  obtain ⟨V,dist⟩ := pivot
  let a (b : Bool) (W : Probe (ForkRoot ⊕ Fin 2)) := rooted (trimRel P) W (F.trimOrder b)
  let c (b : Bool) (W : Probe (ForkRoot ⊕ Fin 2)) := rooted (trimRel Q) W (G.trimOrder b)
  have trimmed := trim_deck P Q deck (by omega)
  have eq := align_of_pivot (a false) (a true) (c false) (c true) (requireExclusive V) dist
    (fun W => marked_sum_eq trimmed hkm trimMarker F.trim_marker G.trim_marker F.trim_weight_pos.ne'
      W (by simp [ForkRoot,TrimWitness]; omega))
    (fun W => guarded_cross F G same deck hkm hk V W)
  exact eq.elim (fun h => ⟨false,congrFun h.1⟩) (fun h => ⟨true,congrFun h.1⟩)

theorem enhanced_pair_statistics (F : MiddleFork P) (G : MiddleFork Q)
    (geometry : (DeckLocal.Height.label P.before F.left ≠ DeckLocal.Height.label P.before F.right ∨
      CommonUpper F) ∨ FuturePivot F)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    ∃ (b : Bool) (g : Equiv.Perm (Fin (m+1))),
      (∀ x,attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x) ∧
      (∀ x,layer Q (g x) = layer P x) ∧
      (∀ W : Probe (ForkRoot ⊕ Fin 2), rooted P.before W (F.order false) = rooted Q.before W (G.order b)) := by
  rcases geometry with easy | pivot
  · exact full_pair_statistics F G easy deck hkm hk five
  by_cases same : DeckLocal.Height.label P.before F.left = DeckLocal.Height.label P.before F.right
  · obtain ⟨b,trim⟩ := guard_alignment F G (congrArg Prod.fst same) pivot deck hkm hk
    obtain ⟨g,tags,layers⟩ := align_at_either_orientation F G same deck (by omega) hk five b
    have bottom : g P.bot = Q.bot := (layer_bottom_iff _).1 ((layers _).trans ((layer_bottom_iff _).2 rfl))
    exact ⟨b,g,tags,layers,fun W => restore_pair F G g tags bottom W (trim W)⟩
  · exact full_pair_statistics F G (.inl same) deck hkm hk five

theorem reconstruct_future_pivot (F : MiddleFork P) {T : EdgeTable} (table : OrientedBase F T)
    (pivot : FuturePivot F) (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  by_cases full : k = m+1
  · subst k
    exact whole_iso P Q deck
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  obtain ⟨b,g,tags,layers,tests⟩ := enhanced_pair_statistics F G (.inr pivot) deck (by omega) hk five
  have clear : rooted P.before (testPair (violates T)) (F.order false) = 0 := by
    apply (testPair_zero_iff _ _ _).2
    intro x y
    apply decide_eq_false (p := _)
    rintro ⟨nx,ny,edge,wrong⟩
    have inh := ((table _ _ ((F.outsideTag_iff _ _).1 nx) ((F.outsideTag_iff _ _).1 ny)).1
      (of_decide_eq_true edge)).2
    simp_all
  have rule := (testPair_zero_iff _ _ _).1 ((tests (testPair (violates T))).symm.trans clear)
  apply iso_of_table_constraints F G b g tags layers table _ deck hkn hk
  intro x y nx ny edge
  by_contra bad
  exact (of_decide_eq_false (rule x y)) ⟨(G.outsideTag_iff _ _).2 nx,(G.outsideTag_iff _ _).2 ny,
    decide_eq_true edge,Bool.eq_false_iff.mpr bad⟩

/-- A distinguishing observation in the proper future of a branch also
permits an arbitrary partial row in the extremal base. -/
theorem reconstruct_pivot_exceptional_row (F : MiddleFork P) {T : EdgeTable} (a : Fin (m+1))
    (low : layer P a = .lower)
    (unique : ∀ x, attachTag P.before (F.order false) x = attachTag P.before (F.order false) a ↔ x = a)
    (base : ExceptRow F a T) (pivot : FuturePivot F)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  by_cases full : k = m+1
  · subst k
    exact whole_iso P Q deck
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  obtain ⟨b,g,tags,layers,pairs⟩ := enhanced_pair_statistics F G (.inr pivot) deck (by omega) hk five
  exact iso_from_exceptional_row F G a low unique base deck hkn hk b g tags layers pairs

#print axioms reconstruct_pivot_exceptional_row
#print axioms enhanced_pair_statistics
#print axioms reconstruct_future_pivot
end
end DeckFork
