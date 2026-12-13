import DeckLocal.HeightProfiles

/-! Strict degree inequalities eliminate impossible comparisons. Saturation of either
endpoint and the pigeonhole principle force additional comparisons. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n : ℕ}

/-- The comparisons left undecided by the strict order, degree saturation and overlap. -/
def Ambiguous (r : Fin n → Fin n → Prop) [DecidableRel r] (x y : Fin n) : Prop :=
  Below (label r x) (label r y) ∧ ¬ FullFuture r x ∧ ¬ FullPast r y ∧
    outDeg r x + inDeg r y + 2 ≤ n

theorem known_iff {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (ir : ∀ x,¬r x x) (tr : ∀ {x y z},r x y → r y z → r x z)
    (is : ∀ x,¬s x x) (ts : ∀ {x y z},s x y → s y z → s x z)
    (e : Equiv.Perm (Fin n)) (matchLabel : ∀ x,label s (e x)=label r x)
    (x y : Fin n) (known : ¬ Ambiguous r x y) : s (e x) (e y) ↔ r x y := by
  classical
  by_cases possible : Below (label r x) (label r y)
  · have ps : Below (label s (e x)) (label s (e y)) := by simpa only [matchLabel] using possible
    by_cases fx : FullFuture r x
    · exact iff_of_true ((fullFuture_iff is ts).mp ((full_congr e matchLabel x).1.mpr fx) _ ps)
        ((fullFuture_iff ir tr).mp fx _ possible)
    by_cases py : FullPast r y
    · exact iff_of_true ((fullPast_iff is ts).mp ((full_congr e matchLabel y).2.mpr py) _ ps)
        ((fullPast_iff ir tr).mp py _ possible)
    have large : n < outDeg r x + inDeg r y + 2 :=
      Nat.lt_of_not_ge (fun h => known ⟨possible,fx,py,h⟩)
    have ne : x ≠ y := by
      rintro rfl
      exact (lt_irrefl _) possible.1
    have out : outDeg s (e x)=outDeg r x := congrArg Prod.fst (matchLabel x)
    have ins : inDeg s (e y)=inDeg r y := congrArg Prod.snd (matchLabel y)
    exact iff_of_true (overlap_forces is ts (e.injective.ne ne) (by simpa only [out,ins] using large))
      (overlap_forces ir tr ne large)
  · apply iff_of_false
    · intro h
      exact possible (by simpa only [matchLabel] using below_of_edge is ts h)
    · exact fun h => possible (below_of_edge ir tr h)

/-- If all ordered comparisons are resolved by the degree profile, it reconstructs the order. -/
theorem forced_reconstruction (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (profile : degreeProfile A.before = degreeProfile B.before)
    (forced : ∀ x y,¬ Ambiguous A.before x y) : Nonempty (A.before ≃r B.before) := by
  obtain ⟨e,matchLabel⟩ := match_labels profile
  exact ⟨⟨e,fun {x y} => known_iff A.irrefl A.trans B.irrefl B.trans e matchLabel x y (forced x y)⟩⟩

#print axioms forced_reconstruction

end DeckLocal.Height
