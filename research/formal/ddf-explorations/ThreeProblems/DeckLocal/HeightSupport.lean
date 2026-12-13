import DeckLocal.HeightNine

/-! Supporting endpoint polynomials certify many comparisons at once. The
actual relation maximizes a recoverable signed edge score. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

variable {n k : ℕ}

/-- One coefficient and a product of affine forms in the four marked endpoint degrees. -/
structure Term (k : ℕ) where
  degree : ℕ
  fits : degree+2≤k
  coefficient : ℤ
  cuts : Fin degree → Cut

def score (terms : List (Term k)) (p q : Degree) : ℤ :=
  (terms.map fun t => t.coefficient*weight t.cuts p q).sum

def bitDiff (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (e : Equiv.Perm (Fin n)) (v : Fin n × Fin n) : ℤ :=
  (if r v.1 v.2 then 1 else 0) - (if s (e v.1) (e v.2) then 1 else 0)

private theorem score_balance {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (e : Equiv.Perm (Fin n)) (matchLabel : ∀ x,label s (e x)=label r x)
    (mom : MomentData r s k) (terms : List (Term k)) :
    ∑ v, bitDiff r s e v * score terms (label r v.1) (label r v.2)=0 := by
  induction terms with
  | nil => simp [score]
  | cons t ts ih =>
    have one : ∑ v,bitDiff r s e v * weight t.cuts (label r v.1) (label r v.2)=0 := by
      rw [←difference_sum e matchLabel t.cuts (mom _ t.fits t.cuts)]
      apply Finset.sum_congr rfl
      intro v _
      by_cases a : r v.1 v.2 <;> by_cases b : s (e v.1) (e v.2) <;>
        simp [bitDiff,difference,a,b]
    have expand (v : Fin n × Fin n) :
        bitDiff r s e v * score (t::ts) (label r v.1) (label r v.2) =
        t.coefficient * (bitDiff r s e v * weight t.cuts (label r v.1) (label r v.2)) +
        bitDiff r s e v * score ts (label r v.1) (label r v.2) := by
      simp only [score,List.map_cons,List.sum_cons]
      ring
    simp only [expand,Finset.sum_add_distrib,←Finset.mul_sum,one,ih,mul_zero,add_zero]

/-- Every unresolved edge receives a nonnegative score and every unresolved nonedge a nonpositive
one. Equalities are allowed, so different polynomials may certify different entries. -/
def Supports (r : Fin n → Fin n → Prop) [DecidableRel r] (P : Degree → Degree → ℤ) : Prop :=
  ∀ v∈unresolved r,
    (r v.1 v.2 → 0≤P (label r v.1) (label r v.2)) ∧
    (¬r v.1 v.2 → P (label r v.1) (label r v.2)≤0)

theorem supporting_comparison (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (e : Equiv.Perm (Fin n))
    (matchLabel : ∀ x,label B.before (e x)=label A.before x) (mom : MomentData A.before B.before k)
    (terms : List (Term k)) (support : Supports A.before (score terms))
    (v : Fin n × Fin n) (hz : score terms (label A.before v.1) (label A.before v.2)≠0) :
    B.before (e v.1) (e v.2) ↔ A.before v.1 v.2 := by
  classical
  have nonneg (w : Fin n × Fin n) (_ : w ∈ Finset.univ) :
      0 ≤ bitDiff A.before B.before e w * score terms (label A.before w.1) (label A.before w.2) := by
    by_cases ha : w∈unresolved A.before
    · obtain ⟨yes,no⟩ := support w ha
      by_cases a : A.before w.1 w.2 <;> by_cases b : B.before (e w.1) (e w.2) <;>
        simp [bitDiff,a,b] <;> first | exact yes a | exact no a
    · have known := known_iff A.irrefl A.trans B.irrefl B.trans e matchLabel w.1 w.2
          (fun h => ha ((mem_unresolved _).2 h))
      simp [bitDiff,known]
  have zero := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp
    (score_balance e matchLabel mom terms) v (Finset.mem_univ _)
  have bit := (mul_eq_zero.mp zero).resolve_right hz
  by_cases a : A.before v.1 v.2 <;> by_cases b : B.before (e v.1) (e v.2) <;>
    simp_all [bitDiff]

/-- Reconstruction by supporting polynomials, each allowed a different zero set. -/
theorem reconstruct_by_supports (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (mom : MomentData A.before B.before k)
    (certifies : ∀ v∈unresolved A.before,∃ terms : List (Term k),
      Supports A.before (score terms) ∧ score terms (label A.before v.1) (label A.before v.2)≠0) :
    Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨e,matchLabel⟩ := match_labels profile
  refine ⟨⟨e,fun {x y} => ?_⟩⟩
  by_cases ha : (x,y)∈unresolved A.before
  · obtain ⟨terms,hs,hz⟩ := certifies (x,y) ha
    exact supporting_comparison A B e matchLabel mom terms hs (x,y) hz
  · exact known_iff A.irrefl A.trans B.irrefl B.trans e matchLabel x y
      (fun h => ha ((mem_unresolved _).2 h))

/-- One strict polynomial classifier on unresolved pairs suffices for the ordinary 9-deck. -/
theorem iso_of_nine_and_classifier (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (hn : 9≤n)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (terms : List (Term 9)) (support : Supports A.before (score terms))
    (strict : ∀ v ∈ unresolved A.before,score terms (label A.before v.1) (label A.before v.2)≠0) :
    Nonempty (A.before ≃r B.before) :=
  reconstruct_by_supports A B five.2.2.2.1 (momentData_of_sameDeck deck hn (by omega))
    (fun v hv => ⟨terms,support,strict v hv⟩)

#print axioms supporting_comparison
#print axioms iso_of_nine_and_classifier

end DeckLocal.Height
