import DeckLocal.EightAtSeventeenModel
import DeckLocal.EightAtSeventeenSymmetry

/-! The ordinal sum of two disjoint-edge matchings has two short anchors.
Each anchor resolves one ordinal factor and determines an automorphism
of the whole quotient. The two matching permutations act independently. -/

namespace DeckLocal.EightAtSeventeen.DoubleMatching

open Evidence DeckLocal.RigidCore

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def partialCheck (a b incCode mask : ℕ) (codes : List ℕ) : Bool :=
  let inc := (digit incCode : Fin b → V)
  fullCover a codes && codes.all (valid a) &&
  listsCover a inc (fun _ _ => true) (List.finRange b) codes &&
  decide (∀ v : V, mask.testBit v.val = true → ∀ u : V,
    (∀ j, key a u (inc j) = key a v (inc j) ∧ key a (inc j) u = key a (inc j) v) → u = v) &&
  decide (∀ p ∈ codes, ∀ q ∈ codes, (∀ j, digit p (inc j) = digit q (inc j)) →
    ∀ i : V, digit p i = digit q i) &&
  decide (∀ p ∈ codes, ∀ v : V, mask.testBit v.val = true → mask.testBit (digit p v).val = true)

theorem partial_of_check {a b incCode mask : ℕ} {codes : List ℕ} (hc : partialCheck a b incCode mask codes = true) :
    PartialAnchor (Rel a) (digit incCode : Fin b → V) (fun i => mask.testBit i.val = true) := by
  dsimp only [partialCheck] at hc
  obtain ⟨h,stable⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨h,faithful⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,traces⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h,maps⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨full,good⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro u v hv same
    apply of_decide_eq_true traces v hv u
    intro j
    have h := same j
    exact ⟨Bool.eq_iff_iff.mpr (Iff.of_eq (congrArg Prod.fst h)),Bool.eq_iff_iff.mpr (Iff.of_eq (congrArg Prod.snd h))⟩
  · intro f copy
    obtain ⟨p,hp,same⟩ := listed maps List.mem_finRange copy (fun _ => rfl)
    exact ⟨autoOf a p ((List.all_eq_true.mp good) _ hp),same⟩
  · intro g h same
    obtain ⟨p,hp,eg⟩ := list_autos full g
    obtain ⟨q,hq,eh⟩ := list_autos full h
    apply RelIso.ext
    intro i
    exact (eg i).trans ((of_decide_eq_true faithful p hp q hq
      (fun j => (eg _).symm.trans ((congrFun same j).trans (eh _))) i).trans (eh _).symm)
  · intro g v hv
    obtain ⟨p,hp,eq⟩ := list_autos full g
    rw [eq]
    exact of_decide_eq_true stable p hp v hv

def group : List ℕ := [16434824,14571144,16434369,14570689]
def base (d : Fin 2) := if d = 0 then 214664 else 256784
def selected (d : Fin 2) := if d = 0 then 15 else 240
def role := Symmetry.role 2 2 2 16434824
def shape := FiveRows.get8 7516

private theorem partials : ∀ d : Fin 2, partialCheck shape 6 (base d) (selected d) group = true := by decide +kernel
private theorem verified : fullCover shape group = true ∧ group.all (valid shape) = true ∧
    Symmetry.tests 2 2 2 16434824 group = true := by decide +kernel
private theorem kept : ∀ d t j, (selected d).testBit (role d t j).val = true := by decide +kernel

theorem reconstruct : Reconstructs 7516 := by
  intro r s _ _ deck free cr onto pr
  apply model_criterion deck (by decide) free cr onto pr (by decide)
  intro cs _ ps
  let blocks : IndependentBlocks (Rel shape) role := Symmetry.blocks verified.1 verified.2.1 verified.2.2
  apply blocks.align_local
  intro d
  exact restricted_moments deck (by decide) (partial_of_check (partials d)) cr cs onto pr ps
    (pairedPort role d) (fun z => kept d z.1 z.2) (fun g z => blockMove blocks d g z)
    (fun g z => blocks.law g d z.1 z.2) (by decide)

#print axioms reconstruct

end DeckLocal.EightAtSeventeen.DoubleMatching
