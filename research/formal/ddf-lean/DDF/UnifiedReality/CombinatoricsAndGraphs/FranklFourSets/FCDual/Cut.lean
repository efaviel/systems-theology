import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Tree
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Masks
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Orbit


/-! Stable tests give cuts of the network. The initial cut has capacity equal to
the target plus the weighted share of the stable test. A checked certificate
therefore constructs a Poonen weight for the actual four-set family. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def pointWeight (w : List Nat) (i : Nat) : Nat := w[i]?.getD 0

def maskScore (n : Nat) (w : List Nat) (s : Nat) : Int :=
  ∑ i : Fin n, (pointWeight w i : Int) * (if s.testBit i.val then 1 else -1)

theorem maskScore_eq (n : Nat) (w : List Nat) (s : Nat) :
    maskScore n w s = FCStructure.share (fun j : Fin n => pointWeight w j.val) (maskSet n s) := by
  simp [maskScore, FCStructure.share]

def spec (n : Nat) (A w : List Nat) : Inputs :=
  let table := Array.ofFn (fun i : Fin (2^n) => maskScore n w i.val)
  let g := maskOf A
  { N := 2^n, neg := fun i => (-table[i]?.getD 0).toNat,
    pos := fun i => (table[i]?.getD 0).toNat, gen := g.testBit }

theorem neg_spec {n : Nat} {A w : List Nat} {i : Nat} (hi : i < 2^n) :
    (spec n A w).neg i = (-(maskScore n w i)).toNat := by simp [spec, hi]

theorem pos_spec {n : Nat} {A w : List Nat} {i : Nat} (hi : i < 2^n) :
    (spec n A w).pos i = (maskScore n w i).toNat := by simp [spec, hi]

abbrev Test (n : Nat) (A : List Nat) :=
  {B : Family (Fin n) // StableTest (maskFamily n A) B}

def member {n : Nat} {A : List Nat} (x : Test n A) (s : Nat) : Bool :=
  if s < 2^n then decide (maskSet n s ∈ x.1) else s == 2^n

def cost {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) : Int :=
  ∑ s ∈ x.1, FCStructure.share (fun j : Fin n => pointWeight w j.val) s

def target (d : Inputs) : Nat := ∑ s ∈ Finset.range d.N, d.neg s

theorem test_model (n : Nat) (A w : List Nat) (ctx : Decisions) (x : Test n A)
    (hx : Fits ctx (member x)) : Model (spec n A w) ctx (member x) := by
  refine ⟨by simp [member,spec], by simp [member,spec], hx.1, hx.2, ?_⟩
  intro a g ha hag had hgd
  change a < 2^n at ha
  change (a ||| g) < 2^n at hag
  have hg : g < 2^n := Nat.lt_of_le_of_lt Nat.right_le_or hag
  have hma : maskSet n a ∈ x.1 := by simpa [member,ha] using had
  have goal : maskSet n (a ||| g) ∈ x.1 := by
    rw [maskSet_or]
    rcases Bool.or_eq_true_iff.mp hgd with h | h
    · apply x.2.2 _ hma
      exact mem_maskFamily.mpr ⟨g, (maskOf_bit _ _).mp h, rfl⟩
    · apply x.2.1 _ hma
      simpa [member,hg] using hx.1 g h
  simpa [member,hag] using goal

theorem root_fits {N : Nat} {A : List Nat} (x : Test N A) : Fits {} (member x) := by
  simp [Fits]

theorem initial_cut {n : Nat} {A w : List Nat} (x : Test n A) :
    potential (spec n A w) (member x) {} - (target (spec n A w) : Int) = cost w x := by
  let d := spec n A w
  change potential d (member x) {} - (target d : Int) = _
  simp only [potential, bankSum, Std.TreeMap.getD_emptyc, impCredit, Nat.cast_zero, ite_self,
    Finset.sum_const_zero, add_zero, target, Nat.cast_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range (2^n),
        if maskSet n i ∈ x.1 then maskScore n w i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hb : i < 2^n := Finset.mem_range.mp hi
      by_cases hit : maskSet n i ∈ x.1
      all_goals simp [negCredit, posCredit, member, hb, hit, d, neg_spec hb, pos_spec hb]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [maskScore_eq]
      calc
        _ = ∑ s : Finset (Fin n), if s ∈ x.1 then
            FCStructure.share (fun j : Fin n => pointWeight w j.val) s else 0 :=
          Equiv.sum_comp (Equiv.ofBijective _ (maskSet_bijective n))
            (fun s => if s ∈ x.1 then FCStructure.share (fun j : Fin n => pointWeight w j.val) s else 0)
        _ = _ := by rw [← Finset.sum_filter]; simp [cost]


end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

