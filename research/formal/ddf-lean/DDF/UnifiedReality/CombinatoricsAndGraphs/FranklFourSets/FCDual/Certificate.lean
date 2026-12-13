import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Cut
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCExact.Catalogue

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def groupOK (n : Nat) (A w : List Nat) (p : Nat) : Bool :=
  FCExact.Catalogue.valid n p && FCExact.Catalogue.matchesRow n p A A true &&
    (List.range n).all fun i => pointWeight w (FCExact.Catalogue.point p i) == pointWeight w i

def action (n : Nat) (p s : Nat) : Nat := FCExact.Catalogue.pull p s n

private theorem pull_small (p a n : Nat) : FCExact.Catalogue.pull p a n < 2^n := by
  induction n with
  | zero => simp [FCExact.Catalogue.pull]
  | succ n ih =>
    rw [FCExact.Catalogue.pull]
    apply Nat.or_lt_two_pow
    · split
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      · positivity
    · exact ih.trans (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem decide_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hP : P
  · simp [hP, h.mp hP]
  · simp [hP, mt h.mpr hP]

theorem valid_sym {n : Nat} {A w : List Nat} {p : Nat} (ok : groupOK n A w p = true) :
    Symmetric (2^n) (member (n := n) (A := A)) (cost w) {} (action n) p := by
  obtain ⟨⟨hv,hm⟩,hw⟩ : (FCExact.Catalogue.valid n p = true ∧ FCExact.Catalogue.matchesRow n p A A true = true) ∧
      ∀ i < n, pointWeight w (FCExact.Catalogue.point p i) = pointWeight w i := by
    simpa [groupOK, List.all_eq_true] using ok
  let e := FCExact.Catalogue.permutation hv
  have hG : FCDual.rename e (maskFamily n A) = maskFamily n A := FCExact.Catalogue.matches_equal hv hm
  refine ⟨fun s _ => pull_small _ _ _, ?_⟩
  intro x _
  have hy := FCDual.rename_stable e x.2
  rw [hG] at hy
  let y : Test n A := ⟨FCDual.rename e x.1, hy⟩
  refine ⟨y, root_fits y, ?_, ?_⟩
  · change (∑ s ∈ FCDual.rename e x.1, _) = _
    rw [FCDual.rename, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro s _
    unfold FCStructure.share
    calc
      _ = ∑ j : Fin n, (pointWeight w (e j).val : Int) *
            (if e j ∈ e.finsetCongr s then (1 : Int) else -1) :=
        (Equiv.sum_comp e (fun j => (pointWeight w j.val : Int) *
          (if j ∈ e.finsetCongr s then (1 : Int) else -1))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        simp [show pointWeight w (e j).val = pointWeight w j.val from hw j.val j.isLt]
  · intro s hs
    have hp := pull_small p s n
    simp only [member, hs, hp, action, ite_true]
    have he := FCExact.Catalogue.image_pull hv s
    change decide (maskSet n s ∈ FCDual.rename e x.1) = decide (maskSet n (FCExact.Catalogue.pull p s n) ∈ x.1)
    rw [← he]
    change decide (e.finsetCongr (maskSet n (FCExact.Catalogue.pull p s n)) ∈ FCDual.rename e x.1) = _
    exact decide_eq_of_iff (FCDual.mem_rename e x.1 _)

def certify (n : Nat) (A w group : List Nat) (tr : Tree) : Bool :=
  let d := spec n A w
  (List.range n).any (fun i => decide (0 < pointWeight w i)) &&
    group.all (groupOK n A w) &&
    treeCheck d (action n) tr {} group {} (target d)

theorem forces {n : Nat} {A w group : List Nat} {tr : Tree}
    (ok : certify n A w group tr = true) :
    ¬HasDeficientExtension (maskFamily n A) := by
  obtain ⟨⟨hn,hg⟩,ht⟩ : ((∃ i < n, 0 < pointWeight w i) ∧
      ∀ p ∈ group, groupOK n A w p = true) ∧ _ := by
    simpa [certify, List.any_eq_true, List.all_eq_true] using ok
  have checked := treeCheck_sound (B := member (n := n) (A := A)) (cost := cost w)
    (test_model n A w) (fun p hp => valid_sym (hg p hp))
    (fun x _ => (initial_cut x).le) ht
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
  intro impossible
  apply impossible
  obtain ⟨i,hi,hp⟩ := hn
  refine ⟨fun j => (pointWeight w j : Real), fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · refine ⟨⟨i,hi⟩, ?_⟩
    change (0 : Real) < (pointWeight w i : Real)
    exact_mod_cast hp
  · intro B hB
    let x : Test n A := ⟨B,hB⟩
    have h := checked x (root_fits x)
    change 0 ≤ ∑ s ∈ B, FCStructure.share (fun j : Fin n => pointWeight w j.val) s at h
    rw [FCStructure.share_sum] at h
    change (0 : Real) ≤ ∑ j : Fin n, (pointWeight w j.val : Real) * (frequencyRow B j : Real)
    exact_mod_cast h

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
