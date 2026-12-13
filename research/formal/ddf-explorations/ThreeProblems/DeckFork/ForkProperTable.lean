import DeckFork.ForkGuardPlacement

/-! For a fork with a coherent oriented two-point extension deck, the table
need only constrain the two proper extremal ranks. Mandatory bound edges may
share attachment tags with missing lower-to-upper edges. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

def ProperTable (F : MiddleFork P) (T : EdgeTable) : Prop :=
  ∀ x y, layer P x = .lower → layer P y = .upper →
    (P.before x y ↔ T (attachTag P.before (F.order false) x) (attachTag P.before (F.order false) y) = true)

private def badPairs (F : MiddleFork P) (b : Bool) (T : EdgeTable) : Finset (Fin (m+1) × Fin (m+1)) :=
  univ.filter fun a => P.before a.1 a.2 ∧
    T (attachTag P.before (F.order b) a.1) (attachTag P.before (F.order b) a.2) = false

private theorem pair_card (F : MiddleFork P) (b : Bool) (T : EdgeTable) :
    rooted P.before (testPair (fun s t e => e && !T s t)) (F.order b) = ((badPairs F b T).card : ℤ) := by
  let _ : DecidableEq (Fin 2) := fun i j => Classical.propDecidable (i=j)
  unfold rooted
  calc
    _ = ∑ a : Fin (m+1) × Fin (m+1), if P.before a.1 a.2 ∧
      T (attachTag P.before (F.order b) a.1) (attachTag P.before (F.order b) a.2) = false then (1:ℤ) else 0 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv _) _ _
      intro f
      let t := T (attachTag P.before (F.order b) (f 0)) (attachTag P.before (F.order b) (f 1))
      change (if decide (P.before (f 0) (f 1)) && !t then (1:ℤ) else 0) =
        if P.before (f 0) (f 1) ∧ t=false then 1 else 0
      by_cases h : P.before (f 0) (f 1) <;> cases t <;> simp [h]
    _ = _ := by rw [← Finset.sum_filter]; simp [badPairs]

private theorem forced_not_proper (F : MiddleFork P) (G : MiddleFork Q) {b : Bool} (g : Equiv.Perm (Fin (m+1)))
    (tags : ∀ x, attachTag Q.before (G.order b) (g x)=attachTag P.before (F.order false) x)
    (levels : ∀ x,layer Q (g x)=layer P x) {x y : Fin (m+1)} (edge : P.before x y)
    (off : ¬(layer P x = .lower ∧ layer P y = .upper)) : Q.before (g x) (g y) := by
  by_cases mx : IsMiddle P.before x
  · obtain ⟨i,e⟩ := (F.member false).1 mx
    rw [(tag_condition (tags x) i).1.mpr e]
    exact (tag_condition (tags y) i).2.2.mpr (e ▸ edge)
  by_cases my : IsMiddle P.before y
  · obtain ⟨i,e⟩ := (F.member false).1 my
    rw [(tag_condition (tags y) i).1.mpr e]
    exact (tag_condition (tags x) i).2.1.mpr (e ▸ edge)
  obtain xb | yt | bad := permitted_of_outside_edge F mx my edge
  · have qxb := (layer_bottom_iff _).1 ((levels x).trans xb.1)
    have qyb : g y ≠ Q.bot := fun eq => xb.2 ((levels y).symm.trans ((layer_bottom_iff _).2 eq))
    exact qxb ▸ Q.bot_before _ qyb
  · have qyt := (layer_top_iff G _).1 ((levels y).trans yt.1)
    have qxt : g x ≠ Q.top := fun eq => yt.2 ((levels x).symm.trans ((layer_top_iff G _).2 eq))
    exact qyt ▸ Q.before_top _ qxt
  · exact (off bad).elim

theorem reconstruct_proper_table (F : MiddleFork P) {T : EdgeTable} (base : ProperTable F T)
    (geometry : (DeckLocal.Height.label P.before F.left ≠ DeckLocal.Height.label P.before F.right ∨
      CommonUpper F) ∨ FuturePivot F)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    Nonempty (P.before ≃r Q.before) := by
  by_cases full : k=m+1
  · subst k
    exact whole_iso P Q deck
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  obtain ⟨b,g,tags,levels,tests⟩ := enhanced_pair_statistics F G geometry deck (by omega) hk five
  let d := g.prodCongr g
  have eq := tests (testPair (fun s t e => e && !T s t))
  rw [pair_card,pair_card] at eq
  have sizes : (badPairs F false T).card=(badPairs G b T).card := by exact_mod_cast eq
  have sub : (badPairs F false T).map d.toEmbedding ⊆ badPairs G b T := by
    intro p hp
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_map.mp hp
    obtain ⟨edge,bad⟩ := (mem_filter.mp mem).2
    have off : ¬(layer P x = .lower ∧ layer P y = .upper) :=
      fun h => Bool.noConfusion (((base _ _ h.1 h.2).1 edge).symm.trans bad)
    apply mem_filter.mpr
    refine ⟨mem_univ _,forced_not_proper F G g tags levels edge off,?_⟩
    change T (attachTag Q.before (G.order b) (g x)) (attachTag Q.before (G.order b) (g y)) = false
    rw [tags,tags]
    exact bad
  have fullSet := eq_of_subset_of_card_le sub (by simpa only [card_map] using sizes.ge)
  apply iso_of_outside_inclusion F G g tags _ deck hkn hk
  intro x y nx ny edge
  have qx := (middle_tag_iff F G b (tags x)).not.mpr nx
  have qy := (middle_tag_iff F G b (tags y)).not.mpr ny
  have allowed := permitted_of_outside_edge G qx qy edge
  rw [levels,levels] at allowed
  obtain xb | yt | proper := allowed
  · exact ((layer_bottom_iff _).1 xb.1) ▸ P.bot_before _ (fun h => xb.2 ((layer_bottom_iff _).2 h))
  · exact ((layer_top_iff F _).1 yt.1) ▸ P.before_top _ (fun h => yt.2 ((layer_top_iff F _).2 h))
  · by_cases good : T (attachTag P.before (F.order false) x) (attachTag P.before (F.order false) y) = true
    · exact (base _ _ proper.1 proper.2).2 good
    · have mem : d.toEmbedding (x,y) ∈ badPairs G b T := by
        apply mem_filter.mpr
        refine ⟨mem_univ _,edge,?_⟩
        change T (attachTag Q.before (G.order b) (g x)) (attachTag Q.before (G.order b) (g y)) = false
        rw [tags,tags]
        exact Bool.eq_false_iff.mpr good
      rw [← fullSet,mem_map'] at mem
      exact (mem_filter.mp mem).2.1

#print axioms reconstruct_proper_table
end
end DeckFork
