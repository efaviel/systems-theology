import DeckFork.ForkMarker
import DeckLocal.DeletionBounds
import DeckLocal.CardCount

/-! Cancelling the least point yields a six-position marker for every fork,
including branches with disjoint sets of proper successors. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DeckLocal.Deletion
open Finset
open scoped Classical
noncomputable section

variable {m k : ℕ}

def skip (P : BoundedCausalSet (Fin (m+1))) : Fin m ↪ Fin (m+1) := P.bot.succAboveEmb

def trimRel (P : BoundedCausalSet (Fin (m+1))) (x y : Fin m) : Prop := P.before (skip P x) (skip P y)

instance (P : BoundedCausalSet (Fin (m+1))) [DecidableRel P.before] : DecidableRel (trimRel P) :=
  fun x y => inferInstanceAs (Decidable (P.before (skip P x) (skip P y)))

theorem skip_ne (P : BoundedCausalSet (Fin (m+1))) (x : Fin m) : skip P x ≠ P.bot := Fin.succAbove_ne _ _

theorem skip_onto (P : BoundedCausalSet (Fin (m+1))) {x : Fin (m+1)} (h : x ≠ P.bot) :
    ∃ t, skip P t = x := Fin.exists_succAbove_eq h

theorem trim_filter (P : BoundedCausalSet (Fin (m+1))) (p : Fin (m+1) → Prop) [DecidablePred p] :
    (univ.filter fun x => p (skip P x)).map (skip P) = (univ.filter p).erase P.bot := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_erase.mpr ⟨skip_ne P x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩⟩
  · intro hy
    obtain ⟨ne,hm⟩ := mem_erase.mp hy
    obtain ⟨x,rfl⟩ := skip_onto P ne
    exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hm).2⟩,rfl⟩

private theorem skip_image (P : BoundedCausalSet (Fin (m+1))) :
    univ.map (skip P) = univ.erase P.bot := by
  simpa using trim_filter P (fun _ => True)

private theorem bottomExtreme (P : BoundedCausalSet (Fin (m+1))) :
    Extreme false P.before P.bot (univ.erase P.bot) := by
  refine ⟨P.irrefl _,fun y hy => ?_⟩
  have rel := P.bot_before y (mem_erase.mp hy).1
  simp [rel,P.asymm rel]

theorem trim_deck (P Q : BoundedCausalSet (Fin (m+1))) [DecidableRel P.before] [DecidableRel Q.before]
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) : SameDeck (trimRel P) (trimRel Q) k := by
  have eq := (cancel_extreme (notMem_erase P.bot univ) (notMem_erase Q.bot univ)
    (bottomExtreme P) (bottomExtreme Q) k).1 (by
      intro j hj
      simpa using induced_of_sameDeck (DeckLocal.sameDeck_down deck hkn hj))
  have one (A : BoundedCausalSet (Fin (m+1))) :
      induced A.before (univ.erase A.bot) k = induced (trimRel A) univ k := by
    rw [← skip_image]
    exact induced_map _ _ (skip A) (fun _ _ => Iff.rfl) _ _
  apply sameDeck_of_induced
  exact (one P).symm.trans ((eq k (le_refl _)).trans (one Q))

variable {P : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before]

theorem trim_in (x : Fin m) : inDeg (trimRel P) x + 1 = inDeg P.before (skip P x) := by
  have h := congrArg Finset.card (trim_filter P (fun z => P.before z (skip P x)))
  rw [card_map] at h
  exact (congrArg (· + 1) h).trans (card_erase_add_one (mem_filter.mpr
    ⟨mem_univ _,P.bot_before _ (skip_ne P x)⟩))

theorem trim_out (x : Fin m) : outDeg (trimRel P) x = outDeg P.before (skip P x) := by
  have h := congrArg Finset.card (trim_filter P (P.before (skip P x)))
  rw [card_map,erase_eq_of_notMem (by
    intro hm
    exact P.asymm (P.bot_before _ (skip_ne P x)) (mem_filter.mp hm).2)] at h
  exact h

private theorem order_ne_bot (F : MiddleFork P) (b : Bool) (i : ForkRoot) : F.order b i ≠ P.bot := by
  intro h
  have mid : IsMiddle P.before (F.order b i) := by
    apply (F.exhaustive _).2
    cases b <;> fin_cases i <;> simp [MiddleFork.order]
  obtain ⟨a,ba,az⟩ := below_chain mid.2
  exact P.asymm ba (h ▸ az)

def MiddleFork.trimOrder (F : MiddleFork P) (b : Bool) : ForkRoot → Fin m := fun i =>
  Classical.choose (skip_onto P (order_ne_bot F b i))

@[simp] theorem MiddleFork.skip_trimOrder (F : MiddleFork P) (b : Bool) (i : ForkRoot) :
    skip P (F.trimOrder b i) = F.order b i := Classical.choose_spec (skip_onto P (order_ne_bot F b i))

private theorem middle_lift (F : MiddleFork P) (b : Bool) :
    skip P ∘ F.trimOrder b = F.order b := funext (F.skip_trimOrder b)

abbrev TrimWitness := Unit ⊕ (Unit ⊕ Unit)

private def trimShape : Probe ForkRoot := fun E A =>
  if A 0 1 && A 0 2 && !E 1 2 && !A 1 2 && !A 2 1 then 1 else 0

def trimMarker : Probe (ForkRoot ⊕ TrimWitness) :=
  gate trimShape (glue (lowerDegree 0 0) (glue (upperDegree 1 1) (upperDegree 2 1)))

def trimWeight (F : MiddleFork P) : ℤ :=
  (inDeg (trimRel P) (F.trimOrder false 0) : ℤ) * ((outDeg P.before F.left : ℤ) - 1) *
    ((outDeg P.before F.right : ℤ) - 1)

private theorem trim_value (z : ForkRoot → Fin m) :
    rooted (trimRel P) trimMarker z =
    if ForkShapeAt P.before (skip P ∘ z) then (inDeg (trimRel P) (z 0) : ℤ) *
      ((outDeg P.before (skip P (z 1)) : ℤ) - 1) * ((outDeg P.before (skip P (z 2)) : ℤ) - 1) else 0 := by
  have shape : evalProbe (trimRel P) trimShape z = if ForkShapeAt P.before (skip P ∘ z) then 1 else 0 := by
    have same : ForkShapeAt (trimRel P) z ↔ ForkShapeAt P.before (skip P ∘ z) := by
      simp [ForkShapeAt,trimRel]
    by_cases h : ForkShapeAt (trimRel P) z
    · rw [ite_eq_left (same.mp h)]
      simpa [evalProbe,trimShape,ForkShapeAt,and_assoc] using h
    · rw [ite_eq_right (same.not.mp h)]
      simpa [evalProbe,trimShape,ForkShapeAt,and_assoc] using h
  simp only [trimMarker,rooted_gate,rooted_glue,shape,rooted_lowerDegree,rooted_upperDegree,sub_zero,trim_out]
  by_cases h : ForkShapeAt P.before (skip P ∘ z) <;> simp [h,mul_assoc]

theorem MiddleFork.trim_weight_pos (F : MiddleFork P) : 0 < trimWeight F := by
  have s := ((F.exhaustive F.stem).2 (Or.inl rfl)).2
  have l := ((F.exhaustive F.left).2 (Or.inr (Or.inl rfl))).1
  have r := ((F.exhaustive F.right).2 (Or.inr (Or.inr rfl))).1
  have old := trim_in (P := P) (F.trimOrder false 0)
  rw [F.skip_trimOrder] at old
  change _ + 1 = inDeg P.before F.stem at old
  exact mul_pos (mul_pos (by omega) (by omega)) (by omega)

theorem MiddleFork.trim_marker (F : MiddleFork P) : TwoMarks (rooted (trimRel P) trimMarker)
    (F.trimOrder false) (F.trimOrder true) (trimWeight F) := by
  intro z
  have ne : F.trimOrder false ≠ F.trimOrder true := fun e => F.apart (by
    have h := congrArg (skip P) (congrFun e 1)
    rwa [F.skip_trimOrder,F.skip_trimOrder] at h)
  rw [trim_value]
  by_cases ef : z = F.trimOrder false
  · subst z
    simp only [middle_lift,ite_eq_left (F.shape false),F.skip_trimOrder,ite_eq_right ne,add_zero,ite_true]
    rfl
  by_cases et : z = F.trimOrder true
  · subst z
    simp only [middle_lift,ite_eq_left (F.shape true),F.skip_trimOrder,ite_eq_right ne.symm,zero_add,ite_true]
    have center : F.trimOrder true 0 = F.trimOrder false 0 :=
      (skip P).injective (by rw [F.skip_trimOrder,F.skip_trimOrder]; rfl)
    rw [center]
    change _ * ((_ : ℤ) - 1) * (_ - 1) = _ * (_ - 1) * (_ - 1)
    exact mul_right_comm _ _ _
  simp only [ite_eq_right ef,ite_eq_right et,add_zero]
  by_cases shape : ForkShapeAt P.before (skip P ∘ z)
  · rw [ite_eq_left shape]
    have cmp (b : Bool) (bad : z ≠ F.trimOrder b) : skip P ∘ z ≠ F.order b := by
      intro eq
      apply bad
      funext i
      apply (skip P).injective
      exact (congrFun eq i).trans (F.skip_trimOrder b i).symm
    have weight := F.marker (skip P ∘ z)
    rw [forkMarker_value,ite_eq_left shape,ite_eq_right (cmp false ef),ite_eq_right (cmp true et),
      add_zero] at weight
    have low := trim_in (P := P) (z 0)
    unfold tripleWeight at weight
    simp only [Function.comp_apply,← low,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at weight
    have pos : (0 : ℤ) < (inDeg (trimRel P) (z 0) : ℤ) + 1 := by positivity
    apply (mul_eq_zero.mp ?_).resolve_left pos.ne'
    simpa only [← mul_assoc] using weight
  · exact ite_eq_right shape

#print axioms trim_deck
#print axioms MiddleFork.trim_marker
end
end DeckFork
