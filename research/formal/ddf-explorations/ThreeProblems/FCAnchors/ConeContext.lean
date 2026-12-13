import FCAnchors.Cone

/-! Contextual union inequalities for splitting stable tests on one mask. -/

namespace ThreeProblems.FCAnchors.UnionCone

open ThreeProblems.FCDual
open ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def legalIn (n : Nat) (A yes no : List Nat) (t : Term) : Bool :=
  legal n (A ++ yes) t || decide
    (t.a < 2^n ∧ t.b < 2^n ∧ (t.a ||| t.b) < 2^n ∧ t.v < 2^n ∧
      (t.v ∈ yes ∨ ((t.a ||| t.b) = t.b ∧ t.a ∈ no)))

private def extend {n} {A : List Nat} (x : Test n A) (yes : List Nat)
    (hy : ∀ y ∈ yes, maskSet n y ∈ x.val) : Test n (A ++ yes) := by
  refine ⟨x.val,x.property.1,?_⟩
  intro s hs t ht
  obtain ⟨g,hg,rfl⟩ := mem_maskFamily.mp ht
  rcases List.mem_append.mp hg with h | h
  · exact x.property.2 _ hs _ (mem_maskFamily.mpr ⟨g,h,rfl⟩)
  · exact x.property.1 _ hs _ (hy _ h)

private theorem context_atom {n : Nat} {A yes no : List Nat} (x : Test n A) (t : Term)
    (hy : ∀ y ∈ yes, maskSet n y ∈ x.val)
    (hn : ∀ z ∈ no, maskSet n z ∉ x.val) (ht : legalIn n A yes no t = true) :
    0 ≤ ∑ i ∈ Finset.range (2^n), atom t i * bit x i := by
  rcases Bool.or_eq_true_iff.mp ht with regular | special
  · exact atom_nonnegative (extend x yes hy) t regular
  obtain ⟨a,b,c,v,side⟩ := of_decide_eq_true special
  rw [atom_sum x t a b c v]
  apply mul_nonneg (by positivity)
  rcases side with hv | ⟨hab,ha⟩
  · have present := hy _ hv
    have closed : maskSet n t.a ∈ x.val → maskSet n t.b ∈ x.val →
        maskSet n (t.a ||| t.b) ∈ x.val := by
      intro aa bb
      rw [maskSet_or]
      exact x.property.1 _ aa _ bb
    by_cases aa : maskSet n t.a ∈ x.val <;> by_cases bb : maskSet n t.b ∈ x.val <;>
      by_cases cc : maskSet n (t.a ||| t.b) ∈ x.val <;> simp_all [bit]
  · have absent := hn _ ha
    rw [hab]
    unfold bit
    split_ifs <;> omega

theorem context_cost {n : Nat} {A yes no w : List Nat} (x : Test n A)
    (hy : ∀ y ∈ yes, maskSet n y ∈ x.val)
    (hn : ∀ z ∈ no, maskSet n z ∉ x.val) (ts : List Term)
    (ok : ∀ t ∈ ts, legalIn n A yes no t = true)
    (balance : ∀ i < 2^n, coefficient ts i = maskScore n w i) : 0 ≤ cost w x := by
  rw [← score_eq]
  have all : ∀ (us : List Term), (∀ t ∈ us, legalIn n A yes no t = true) →
      0 ≤ ∑ i ∈ Finset.range (2^n), coefficient us i * bit x i := by
    intro us
    induction us with
    | nil => simp [coefficient]
    | cons t us ih =>
      intro h
      have head := context_atom x t hy hn (h _ (by simp))
      have tl := ih (fun a ha => h _ (List.mem_cons_of_mem t ha))
      simpa only [coefficient,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib] using add_nonneg head tl
  exact (all ts ok).trans_eq (Finset.sum_congr rfl (fun i hi => by rw [balance i (Finset.mem_range.mp hi)]))

theorem split_positive {n : Nat} {A w : List Nat} (s : Nat) (plus minus : List Term)
    (hw : ∃ i < n, 0 < pointWeight w i)
    (hp : ∀ t ∈ plus, legalIn n A [s] [] t = true)
    (hm : ∀ t ∈ minus, legalIn n A [] [s] t = true)
    (bp : ∀ i < 2^n, coefficient plus i = maskScore n w i)
    (bm : ∀ i < 2^n, coefficient minus i = maskScore n w i) :
    ¬HasDeficientExtension (maskFamily n A) := by
  apply forcesOfRows hw
  intro x
  by_cases hs : maskSet n s ∈ x.val
  · exact context_cost x (by simpa using hs) (by simp) plus hp bp
  · exact context_cost x (by simp) (by simpa using hs) minus hm bm

#print axioms split_positive

end ThreeProblems.FCAnchors.UnionCone

