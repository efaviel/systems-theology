import FCDual.Branching

/-! Pair moments over all stable tests with the same weighted share as a
fixed test. Every checked coordinate symmetry permutes this finite collection. -/

namespace ThreeProblems.FCRectangles

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

abbrev Same {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) :=
  {y : Test n A // cost w y = cost w x ∧ member y 0 = member x 0 ∧
      member y (2^n-1) = member x (2^n-1)}

noncomputable instance sameFinite {n : Nat} {A w : List Nat} {x : Test n A} : Fintype (Same w x) :=
  Fintype.ofFinite _

def bitPair (B : Nat → Bool) (a b : Nat) : Int := if B a && B b then 1 else 0

noncomputable def moment {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) (a b : Nat) : Int :=
  ∑ t : Same w x, bitPair (member t.1) a b

theorem moment_comm {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) (a b : Nat) :
    moment w x a b = moment w x b a := by simp [moment,bitPair,Bool.and_comm]

theorem pull_bound (n p a : Nat) : action n p a < 2^n := by
  unfold action
  induction n with
  | zero => simp [FCExact.Catalogue.pull]
  | succ n ih =>
    rw [FCExact.Catalogue.pull]
    apply Nat.or_lt_two_pow
    · split
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      · positivity
    · exact ih.trans (Nat.pow_lt_pow_right (by decide) (by omega))

theorem moment_pull {n p a b : Nat} {A w : List Nat} (x : Test n A)
    (ok : groupOK n A w p = true) (ha : a < 2^n) (hb : b < 2^n) :
    moment w x a b = moment w x (action n p a) (action n p b) := by
  classical
  have hv : FCExact.Catalogue.valid n p = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  let e := FCExact.Catalogue.permutation hv
  have zeroFix : action n p 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp [action,FCExact.Catalogue.pull_testBit]
  have topFix : action n p (2^n-1) = 2^n-1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have hpi : FCExact.Catalogue.point p i < n := (e ⟨i,hi⟩).isLt
      simp [action,FCExact.Catalogue.pull_testBit,Nat.testBit_two_pow_sub_one,hi,hpi]
    · simp [action,FCExact.Catalogue.pull_testBit,Nat.testBit_two_pow_sub_one,hi]
  have liftTest (t : Same w x) : ∃ z : Same w x, ∀ s < 2^n,
      member z.1 s = member t.1 (action n p s) := by
    obtain ⟨y,_,eq,matchBits⟩ := (valid_sym ok).2 t.1 (root_fits _)
    have h0 := matchBits 0 (by positivity)
    have ht := matchBits (2^n-1) (Nat.sub_lt (by positivity) (by decide))
    rw [zeroFix] at h0
    rw [topFix] at ht
    exact ⟨⟨y,eq.trans t.2.1,h0.trans t.2.2.1,ht.trans t.2.2.2⟩,matchBits⟩
  choose f h using liftTest
  have image (t : Same w x) (s : Finset (Fin n)) :
      e.finsetCongr s ∈ (f t).1.1 ↔ s ∈ t.1.1 := by
    obtain ⟨k,hk⟩ := (maskSet_bijective n).surjective (e.finsetCongr s)
    have back : maskSet n (action n p k.val) = s :=
      e.finsetCongr.injective ((FCExact.Catalogue.image_pull hv k.val).trans hk)
    have eq := h t k.val k.isLt
    change maskSet n k.val = e.finsetCongr s at hk
    simp only [member,k.isLt,pull_bound,ite_true,hk,back] at eq
    by_cases v : e.finsetCongr s ∈ (f t).1.1 <;> by_cases u : s ∈ t.1.1 <;> simp_all
  have inj : Function.Injective f := by
    intro t u eq
    apply Subtype.ext
    apply Subtype.ext
    ext s
    rw [←image t s, ←image u s,eq]
  let perm : Equiv.Perm (Same w x) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  unfold moment
  calc
    _ = ∑ t : Same w x, bitPair (member (f t).1) a b :=
      (Equiv.sum_comp perm (fun t => bitPair (member t.1) a b)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [bitPair,h t a ha,h t b hb]

private theorem cost_bits {n : Nat} {A : List Nat} (w : List Nat) (y : Test n A) :
    ∑ a ∈ Finset.range (2^n), maskScore n w a * bitPair (member y) a a = cost w y := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [bitPair,Bool.and_self,member,Fin.isLt,ite_true,decide_eq_true_eq,
    mul_ite,mul_one,mul_zero,maskScore_eq]
  calc
    _ = ∑ s : Finset (Fin n), if s ∈ y.1 then
        FCStructure.share (fun j : Fin n => pointWeight w j.val) s else 0 :=
      Equiv.sum_comp (Equiv.ofBijective _ (maskSet_bijective n)) _
    _ = _ := by rw [← Finset.sum_filter]; simp [cost]

theorem moment_cost {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) :
    ∑ a ∈ Finset.range (2^n), maskScore n w a * moment w x a a =
      (Fintype.card (Same w x) : Int) * cost w x := by
  simp only [moment,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [cost_bits,show ∀ t : Same w x, cost w t.1 = cost w x from fun t => t.2.1]

theorem same_card_pos {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) :
    0 < (Fintype.card (Same w x) : Int) := by
  have : Nonempty (Same w x) := ⟨⟨x,rfl,rfl,rfl⟩⟩
  exact_mod_cast Fintype.card_pos

theorem join_bits {n : Nat} {A : List Nat} (y : Test n A) {a b : Nat}
    (ha : a < 2^n) (hb : b < 2^n)
    (va : member y a = true) (vb : member y b = true ∨ b ∈ A) :
    member y (a ||| b) = true := by
  have e := Nat.or_lt_two_pow ha hb
  simp only [member,ha,hb,e,ite_true,decide_eq_true_eq,maskSet_or] at va vb ⊢
  rcases vb with vb | vb
  · exact y.2.1 _ va _ vb
  · exact y.2.2 _ va _ (mem_maskFamily.mpr ⟨_,vb,rfl⟩)

theorem top_bit {n : Nat} {A : List Nat} (x : Test n A)
    (top : A.foldr (· ||| ·) 0 = 2^n-1) (ne : x.1.Nonempty) :
    member x (2^n-1) = true := by
  classical
  obtain ⟨s,hs⟩ := ne
  have fold (l : List Nat) (sub : ∀ g ∈ l, g ∈ A) (u : Finset (Fin n)) (hu : u ∈ x.1) :
      u ∪ maskSet n (l.foldr (· ||| ·) 0) ∈ x.1 := by
    induction l generalizing u with
    | nil =>
      have empty : maskSet n 0 = ∅ := by ext; simp
      simpa [empty] using hu
    | cons a l ih =>
      have ha : maskSet n a ∈ maskFamily n A := mem_maskFamily.mpr ⟨a,sub _ (by simp),rfl⟩
      have next := ih (fun g hg => sub _ (by simp [hg])) (u ∪ maskSet n a) (x.2.2 _ hu _ ha)
      simpa [maskSet_or,Finset.union_assoc] using next
  have full : maskSet n (2^n-1) = Finset.univ := by ext i; simp [Nat.testBit_two_pow_sub_one,i.isLt]
  have bound : 2^n-1 < 2^n := Nat.sub_lt (by positivity) (by decide)
  have hit := fold A (fun _ h => h) s hs
  simpa [member,bound,top,full] using hit

theorem boundary_moments {n : Nat} {A : List Nat} (w) (x : Test n A) :
    moment w x 0 0 = (Fintype.card (Same w x) : Int) * bitPair (member x) 0 0 ∧
    moment w x (2^n-1) (2^n-1) =
      (Fintype.card (Same w x) : Int) * bitPair (member x) (2^n-1) (2^n-1) := by
  constructor
  · simp [moment,bitPair,show ∀ t : Same w x, member t.1 0 = member x 0 from fun t => t.2.2.1]
  · simp [moment,bitPair,show ∀ t : Same w x, member t.1 (2^n-1) = member x (2^n-1) from fun t => t.2.2.2]

#print axioms moment_pull
#print axioms moment_cost

end ThreeProblems.FCRectangles

