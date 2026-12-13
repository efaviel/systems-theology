import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Branching

/-! A union-closed test that contains either input also contains every common
image under adjoining generators. If it contains both inputs, it contains their
union. The two resulting indicator inequalities can be combined with
nonnegative integer coefficients to certify a Poonen weight. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAnchors.UnionCone

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

structure Term where
  a : Nat
  b : Nat
  v : Nat
  k : Nat
deriving DecidableEq, Repr

def upper (A : List Nat) (v : Nat) : Nat :=
  A.foldr (fun g h => if g ||| v = v then g ||| h else h) 0

def legal (n : Nat) (A : List Nat) (t : Term) : Bool := decide
  (t.a < 2^n ∧ t.b < 2^n ∧ (t.a ||| t.b) < 2^n ∧ t.v < 2^n ∧
    (t.a ||| upper A t.v) = t.v ∧ (t.b ||| upper A t.v) = t.v)

def atom (t : Term) (i : Nat) : Int :=
  (if i = (t.a ||| t.b) then (t.k : Int) else 0) +
  (if i = t.v then (t.k : Int) else 0) -
  (if i = t.a then (t.k : Int) else 0) -
  (if i = t.b then (t.k : Int) else 0)

def coefficient (ts : List Term) (i : Nat) : Int := (ts.map fun t => atom t i).sum

theorem upper_adjoin {n : Nat} {A : List Nat} (x : Test n A)
    (parts : List Nat) (inc : ∀ g ∈ parts, g ∈ A) (a v : Nat)
    (ha : maskSet n a ∈ x.val) : maskSet n (a ||| upper parts v) ∈ x.val := by
  induction parts with
  | nil => simpa [upper] using ha
  | cons g gs ih =>
    have tail := ih (fun z hz => inc z (List.mem_cons_of_mem g hz))
    by_cases h : g ||| v = v
    · have hg : maskSet n g ∈ maskFamily n A :=
        mem_maskFamily.mpr ⟨g,inc g (by simp),rfl⟩
      have joined := x.property.2 _ tail _ hg
      simpa [upper,h,maskSet_or,Finset.union_comm,Finset.union_left_comm,Finset.union_assoc] using joined
    · simpa [upper,h] using tail

def bit {n : Nat} {A : List Nat} (x : Test n A) (a : Nat) : Int :=
  if maskSet n a ∈ x.val then 1 else 0

private theorem pair_nonnegative {n : Nat} {A : List Nat} (x : Test n A) (t : Term)
    (av : (t.a ||| upper A t.v) = t.v) (bv : (t.b ||| upper A t.v) = t.v) :
    0 ≤ bit x (t.a ||| t.b) + bit x t.v - bit x t.a - bit x t.b := by
  have ha : maskSet n t.a ∈ x.val → maskSet n t.v ∈ x.val := fun h =>
    av ▸ upper_adjoin x A (fun _ hz => hz) t.a t.v h
  have hb : maskSet n t.b ∈ x.val → maskSet n t.v ∈ x.val := fun h =>
    bv ▸ upper_adjoin x A (fun _ hz => hz) t.b t.v h
  have hu : maskSet n t.a ∈ x.val → maskSet n t.b ∈ x.val →
      maskSet n (t.a ||| t.b) ∈ x.val := by
    intro a b
    rw [maskSet_or]
    exact x.property.1 _ a _ b
  by_cases a : maskSet n t.a ∈ x.val <;> by_cases b : maskSet n t.b ∈ x.val <;>
    by_cases u : maskSet n (t.a ||| t.b) ∈ x.val <;> by_cases v : maskSet n t.v ∈ x.val <;>
    simp_all [bit]

theorem atom_sum {n : Nat} {A : List Nat} (x : Test n A) (t : Term)
    (a : t.a < 2^n) (b : t.b < 2^n) (c : (t.a ||| t.b) < 2^n) (v : t.v < 2^n) :
    (∑ i ∈ Finset.range (2^n), atom t i * bit x i) =
      (t.k : Int) * (bit x (t.a ||| t.b) + bit x t.v - bit x t.a - bit x t.b) := by
  simp only [atom,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_range,a,b,c,v,ite_true]
  ring

theorem atom_nonnegative {n : Nat} {A : List Nat} (x : Test n A)
    (t : Term) (h : legal n A t = true) :
    0 ≤ ∑ i ∈ Finset.range (2^n), atom t i * bit x i := by
  obtain ⟨a,b,c,v,av,bv⟩ := of_decide_eq_true h
  rw [atom_sum x t a b c v]
  exact mul_nonneg (by positivity) (pair_nonnegative x t av bv)

private theorem terms_nonnegative {n : Nat} {A : List Nat} (x : Test n A)
    (ts : List Term) (ok : ∀ t ∈ ts, legal n A t = true) :
    0 ≤ ∑ i ∈ Finset.range (2^n), coefficient ts i * bit x i := by
  induction ts with
  | nil => simp [coefficient]
  | cons t ts ih =>
    have h : 0 ≤ ∑ i ∈ Finset.range (2^n), atom t i * bit x i :=
      atom_nonnegative x t (ok _ (by simp))
    have hs := ih (fun a ha => ok _ (List.mem_cons_of_mem t ha))
    simpa only [coefficient,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib] using add_nonneg h hs

theorem score_eq {n : Nat} {A w : List Nat} (x : Test n A) :
    (∑ i ∈ Finset.range (2^n), maskScore n w i * bit x i) = cost w x := by
  calc
    _ = ∑ i ∈ Finset.range (2^n), if maskSet n i ∈ x.val then maskScore n w i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : maskSet n i ∈ x.val <;> simp [bit,h]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [maskScore_eq]
      calc
        _ = ∑ s : Finset (Fin n), if s ∈ x.val then
            FCStructure.share (fun j : Fin n => pointWeight w j.val) s else 0 :=
          Equiv.sum_comp (Equiv.ofBijective _ (maskSet_bijective n))
            (fun s => if s ∈ x.val then FCStructure.share (fun j : Fin n => pointWeight w j.val) s else 0)
        _ = _ := by rw [← Finset.sum_filter]; simp [cost]

theorem positive {n : Nat} {A w : List Nat} {ts : List Term}
    (hw : ∃ i < n, 0 < pointWeight w i)
    (hleg : ∀ t ∈ ts, legal n A t = true)
    (hcoef : ∀ i < 2^n, coefficient ts i = maskScore n w i) :
    ¬HasDeficientExtension (maskFamily n A) := by
  apply forcesOfRows hw
  intro x
  rw [← score_eq]
  exact (terms_nonnegative x ts hleg).trans_eq (Finset.sum_congr rfl
    (fun i hi => by rw [hcoef i (Finset.mem_range.mp hi)]))


end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAnchors.UnionCone
