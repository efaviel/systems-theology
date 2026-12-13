import DeckLocal.SeventeenCoverageWords
import DeckLocal.ComponentsBound
import Mathlib.Data.List.Nodup

/-! Directed paths on fifteen points with at most two turns. A peak or a valley
is indexed by its shorter arm. A path with two turns is traversed from the
endpoint at which its first run points forward. All three run lengths are positive. -/

namespace DeckLocal.SeventeenCoverage

open DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

def fewTurnWords : List ℕ :=
  [0] ++ (List.range 7).flatMap (fun i => [2^(i+1)-1,2^14-2^(i+1)]) ++
    (List.range 12).flatMap (fun i => (List.range (12-i)).map fun j =>
      2^14-2^(i+j+2)+2^(i+1)-1)

def threeScore (code : ℕ) := computed (rows 15 (wordBefore 15 code)) 3

def FewTurns {V : Type} (r : V → V → Prop) : Prop :=
  ∃ w ∈ fewTurnWords,Nonempty (r ≃r wordRel 15 w)

theorem fewTurns_congr {V W : Type} {r : V → V → Prop} {s : W → W → Prop}
    (e : r ≃r s) (h : FewTurns r) : FewTurns s := by
  obtain ⟨w,mem,⟨f⟩⟩ := h
  exact ⟨w,mem,⟨e.symm.trans f⟩⟩

private def scores : List ℕ := [255500,192424,193048,142396,143548,103744,105328,75100,77020,55400,57560,43884,46188,40096,42448,141218,102708,73749,53125,39924,33538,33663,40299,53750,74624,103833,142593,100805,71556,50281,35916,27701,25180,28201,36916,51781,73556,103305,70289,48724,33708,24329,19979,20354,25454,35583,51349,73664,48454,33148,23118,17604,16150,18604,25118,36148,52454,34388,24068,17903,15285,15910,19778,27193,38763,27483,21028,17759,17220,19259,24028,31983,27435,23876,22686,23561,26501,31810,34244,32764,32988,34764,38244,48214,48148,49273,51589,69953,70788,72453,100373,101748,140690]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem reflected : fewTurnWords.map threeScore=scores := by decide +kernel

private theorem scores_separate : (fewTurnWords.map threeScore).Nodup := by
  rw [reflected]
  decide +kernel

theorem path_fewTurns {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    {k : ℕ} (deck : SameDeck r s k) (low : 4≤k) (cap : k≤15) (hr : FewTurns r) (hs : FewTurns s) :
    Nonempty (r ≃r s) := by
  obtain ⟨u,hu,⟨e⟩⟩ := hr
  obtain ⟨v,hv,⟨f⟩⟩ := hs
  have agree := (walkMoment_congr e 3).symm.trans
    ((walkMoment_of_deck deck cap 3 low).trans (walkMoment_congr f 3))
  have key : threeScore u=threeScore v :=
    (computed_correct _ _).trans (agree.trans (computed_correct _ _).symm)
  have h := List.inj_on_of_nodup_map scores_separate hu hv key
  subst v
  exact ⟨e.trans f.symm⟩

/-- For these connected seventeen-event orders the ordinary directed four-deck already suffices. -/
theorem bounded_fewTurns (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    {k : ℕ} (deck : SameDeck A.before B.before k) (low : 4≤k) (cap : k≤15)
    (ha : FewTurns (inner A)) (hb : FewTurns (inner B)) : Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,ds⟩ := DeckLocal.Deletion.remove_bounds (m:=15) (k:=k) A B rfl
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  obtain ⟨e⟩ := path_fewTurns (ds k (le_refl k)) low cap
    (fewTurns_congr (innerIso A f) ha) (fewTurns_congr (innerIso B g) hb)
  exact ⟨f.trans ((addBoundsRel_congr e).trans g.symm)⟩

#print axioms bounded_fewTurns

end DeckLocal.SeventeenCoverage

