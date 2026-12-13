import DeckLocal.SeventeenCoverageFourteen

/-! The only antichains lost by deletion contain the middle event. Their
other points lie in its incomparable set. -/

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Components DeckLocal.Deletion
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

def neutral (r : A → A → Prop) (m : A) : Finset A :=
  univ.filter (fun x => x≠m ∧ ¬r m x ∧ ¬r x m)

theorem neutral_degree (r : A → A → Prop) [DecidableRel r] (m : A) (asymm : ∀ x y,r x y → ¬r y x) :
    (neutral r m).card+outDeg r m+inDeg r m+1=Fintype.card A := by
  classical
  have ir : ¬r m m := fun h => asymm _ _ h h
  have one (x : A) : (if x≠m ∧ ¬r m x ∧ ¬r x m then 1 else 0)+
      (if r m x then 1 else 0)+(if r x m then 1 else 0)+(if x=m then 1 else 0)=1 := by
    by_cases xm : x=m
    · subst x
      simp [ir]
    by_cases out : r m x
    · simp [out,asymm _ _ out,xm]
    by_cases inn : r x m <;> simp [out,inn,xm]
  have total := sum_congr (s₁:=(univ : Finset A)) rfl (fun x _ => one x)
  have singleton : (univ.filter (fun x : A => x=m))={m} := by ext x; simp
  simp only [sum_add_distrib,sum_boole,Nat.cast_id,singleton,card_singleton,
    sum_const,card_univ,nsmul_eq_mul,mul_one] at total
  unfold neutral outDeg inDeg
  convert! total using 1
  congr! 6

theorem flat_avoids {r : A → A → Prop} (m : A) {p : I → I → Prop} (flat : Flat p)
    (large : (neutral r m).card+1<Fintype.card I) (f : p ↪r r) (i : I) : f i≠m := by
  classical
  intro eq
  let g (j : {z : I // z≠i}) : ↥(neutral r m) :=
    ⟨f j.val,mem_filter.mpr ⟨mem_univ _,fun same => j.property (f.injective (same.trans eq.symm)),
      fun h => flat i j.val (f.map_rel_iff.mp (eq ▸ h)),
      fun h => flat j.val i (f.map_rel_iff.mp (eq ▸ h))⟩⟩
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))
  have bound := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_coe] at bound
  have ct : Fintype.card {z : I // z≠i}=Fintype.card I-1 := by simp
  omega

private def flat_drop_equiv {r : A → A → Prop} (m : A) {p : I → I → Prop} (flat : Flat p)
    (large : (neutral r m).card+1<Fintype.card I) : (p ↪r r) ≃ (p ↪r drop r m) where
  toFun f := ⟨⟨fun i => ⟨f i,flat_avoids m flat large f i⟩,fun _ _ h => f.injective (congrArg Subtype.val h)⟩,f.map_rel_iff⟩
  invFun f := ⟨⟨fun i => (f i).val,Subtype.val_injective.comp f.injective⟩,f.map_rel_iff⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype A] in
theorem dense_small {p : I → I → Prop} {r : A → A → Prop} (none : ∀ x,¬BetweenSides r x)
    (full : Dense p) (f : p ↪r r) : Fintype.card I≤2 := by
  classical
  let hue (x : I) := decide (∃ y,r (f x) y)
  have diff {i j : I} (e : p i j) : hue i≠hue j := by
    have ij := f.map_rel_iff.mpr e
    have out : ∃ y,r (f i) y := ⟨f j,ij⟩
    have sink : ¬∃ y,r (f j) y := fun s => none _ ⟨⟨f i,ij⟩,s⟩
    simp [hue,out,sink]
  have inject : Function.Injective hue := by
    intro i j eq
    by_contra ne
    exact (full i j ne).elim (fun e => diff e eq) (fun e => diff e eq.symm)
  simpa using Fintype.card_le_of_injective hue inject

omit [Fintype A] in
private theorem gone {r : A → A → Prop} {m : A} (mark : Sole r m) (x : {z // z≠m}) :
    ¬BetweenSides (drop r m) x := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact x.property (mark.2 x.val ⟨⟨a.val,ha⟩,⟨b.val,hb⟩⟩)

/-- Every homogeneous count of the base agrees once the neutral set and the
middle event together fit on a card. -/
theorem homogeneous_base {r : A → A → Prop} {s : B → B → Prop} {m : A} {h : B} {k : ℕ}
    (full : HomogeneousCounts r s) (mr : Sole r m) (ms : Sole s h) (two : 2≤k)
    (counts : CountsThrough k (drop r m) (drop s h))
    (smallR : (neutral r m).card+1≤k) (smallS : (neutral s h).card+1≤k) :
    HomogeneousCounts (drop r m) (drop s h) := by
  classical
  intro J inst p hp
  by_cases sm : Fintype.card J≤k
  · exact counts J p sm
  rcases hp with dense|flat
  · have vacant (X : Type) (v : X → X → Prop) (no : ∀ x,¬BetweenSides v x) : IsEmpty (p ↪r v) :=
      ⟨fun e => (Nat.not_le_of_gt (by omega : 2<Fintype.card J)) (dense_small no dense e)⟩
    let : IsEmpty (p ↪r drop r m) := vacant _ _ (gone mr)
    let : IsEmpty (p ↪r drop s h) := vacant _ _ (gone ms)
    simp
  · exact (Nat.card_congr (flat_drop_equiv m flat (by omega))).symm.trans
      ((full J p (Or.inr flat)).trans (Nat.card_congr (flat_drop_equiv h flat (by omega))))

#print axioms homogeneous_base
#print axioms neutral_degree

end
end DeckLocal.SeventeenCoverage.Middle

