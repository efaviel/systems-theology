import DeckLocal.HeightMoments
import DeckLocal.HeightForced

/-! Separating polynomials recover ordered incidence between degree classes and
individual comparisons after removing comparisons already forced by transitivity. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open scoped BigOperators

variable {n d k : ℕ}

def classEdges (r : Fin n → Fin n → Prop) [DecidableRel r] (p q : Degree) : ℤ :=
  ∑ x,∑ y,if r x y ∧ label r x=p ∧ label r y=q then 1 else 0

/-- An annihilating polynomial of degree d extracts a class count from one moment. -/
theorem class_count_of_cut {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (cuts : Fin d → Cut) (p q : Degree)
    (moment : edgeMoment r cuts=edgeMoment s cuts) (sep : weight cuts p q ≠ 0)
    (zeroR : ∀ x y,r x y → (label r x,label r y) ≠ (p,q) → weight cuts (label r x) (label r y)=0)
    (zeroS : ∀ x y,s x y → (label s x,label s y) ≠ (p,q) → weight cuts (label s x) (label s y)=0) :
    classEdges r p q=classEdges s p q := by
  have collapse (u : Fin n → Fin n → Prop) [DecidableRel u]
      (zero : ∀ x y,u x y → (label u x,label u y) ≠ (p,q) → weight cuts (label u x) (label u y)=0) :
      edgeMoment u cuts=classEdges u p q * weight cuts p q := by
    simp only [edgeMoment,classEdges,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases edge : u x y
    · by_cases a : label u x=p
      · by_cases b : label u y=q
        · simp [edge,a,b]
        · have z := zero x y edge (fun h => b (congrArg Prod.snd h))
          simp [edge,b,z]
      · have z := zero x y edge (fun h => a (congrArg Prod.fst h))
        simp [edge,a,z]
    · simp [edge]
  rw [collapse r zeroR,collapse s zeroS] at moment
  exact mul_right_cancel₀ sep moment

def MomentData (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s] (k : ℕ) : Prop :=
  ∀ (d : ℕ),d+2≤k → ∀ cuts : Fin d → Cut,edgeMoment r cuts=edgeMoment s cuts

def difference (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (e : Equiv.Perm (Fin n)) (cuts : Fin d → Cut) (v : Fin n × Fin n) : ℤ :=
  (if r v.1 v.2 then weight cuts (label r v.1) (label r v.2) else 0) -
  (if s (e v.1) (e v.2) then weight cuts (label r v.1) (label r v.2) else 0)

theorem difference_sum {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (e : Equiv.Perm (Fin n)) (matchLabel : ∀ x,label s (e x)=label r x)
    (cuts : Fin d → Cut) (h : edgeMoment r cuts=edgeMoment s cuts) :
    ∑ v,difference r s e cuts v=0 := by
  let f (v : Fin n × Fin n) := if s v.1 v.2 then weight cuts (label s v.1) (label s v.2) else 0
  have align : (∑ v : Fin n × Fin n,
      if s (e v.1) (e v.2) then weight cuts (label r v.1) (label r v.2) else 0) = ∑ v,f v :=
    Fintype.sum_equiv (Equiv.prodCongr e e) _ f (fun v => by simp [f,matchLabel])
  simp only [difference,Finset.sum_sub_distrib]
  rw [align]
  apply sub_eq_zero.mpr
  simpa only [Fintype.sum_prod_type,f,edgeMoment] using h

/-- For any label-preserving matching, a separating polynomial identifies a single ambiguous pair. -/
theorem pair_iff_of_weight (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (e : Equiv.Perm (Fin n))
    (matchLabel : ∀ x,label B.before (e x)=label A.before x)
    (cuts : Fin d → Cut) (moment : edgeMoment A.before cuts=edgeMoment B.before cuts)
    (x y : Fin n) (atPair : weight cuts (label A.before x) (label A.before y) ≠ 0)
    (vanishes : ∀ i j,Ambiguous A.before i j → (i,j) ≠ (x,y) →
      weight cuts (label A.before i) (label A.before j)=0) :
    B.before (e x) (e y) ↔ A.before x y := by
  classical
  have only : ∑ v,difference A.before B.before e cuts v =
      difference A.before B.before e cuts (x,y) := by
    apply Finset.sum_eq_single (x,y)
    · rintro ⟨i,j⟩ _ different
      by_cases ha : Ambiguous A.before i j
      · simp [difference,vanishes i j ha different]
      · simp [difference,known_iff A.irrefl A.trans B.irrefl B.trans e matchLabel i j ha]
    · simp
  have hz := difference_sum e matchLabel cuts moment
  rw [only] at hz
  by_cases a : A.before x y <;> by_cases b : B.before (e x) (e y) <;>
    simp_all [difference]

/-- Each unresolved pair may use its own affine cuts and its own degree budget. -/
theorem reconstruct_by_cuts (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (mom : MomentData A.before B.before k)
    (separates : ∀ x y,Ambiguous A.before x y →
      ∃ d,d+2≤k ∧ ∃ cuts : Fin d → Cut,
        weight cuts (label A.before x) (label A.before y) ≠ 0 ∧
        ∀ i j,Ambiguous A.before i j → (i,j) ≠ (x,y) →
          weight cuts (label A.before i) (label A.before j)=0) :
    Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨e,matchLabel⟩ := match_labels profile
  refine ⟨⟨e,fun {x y} => ?_⟩⟩
  by_cases ha : Ambiguous A.before x y
  · obtain ⟨d,hd,cuts,atPair,others⟩ := separates x y ha
    exact pair_iff_of_weight A B e matchLabel cuts (mom d hd cuts) x y atPair others
  · exact known_iff A.irrefl A.trans B.irrefl B.trans e matchLabel x y ha

#print axioms class_count_of_cut
#print axioms reconstruct_by_cuts

end DeckLocal.Height
