import DeckAlgebra.GapSwap
import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-!
# A connected 17-event collision for directed decks through eight

The three paths, written from their ports, are (8,4), (9,6,2) and (10,7,3,5).
Even depths are below odd depths except at successive vertices on one path.
Vertices 11,12,13 are middle points, each below the corresponding one of 14,15,16.
The two choices reverse the cyclic incidence between ports and these three maxima.
Vertices 0 and 1 are the global bounds. All finite checks use kernel reduction.
-/

namespace DeckPaths

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev V := Fin 17

/-- Row bitsets, with the least significant bit indexed by event zero. -/
def row (side : Bool) : ℕ → ℕ
  | 0 => 131070
  | 1 => 0
  | 2 => 129202
  | 3 => 129106
  | 8 => if side then 84194 else 51426
  | 9 => if side then 53426 else 102578
  | 10 => if side then 106610 else 90226
  | 11 => 16386
  | 12 => 32770
  | 13 => 65538
  | _ => 2

def r (side : Bool) (x y : V) : Prop := (row side x.val).testBit y.val = true

instance (side : Bool) : DecidableRel (r side) := fun x y =>
  inferInstanceAs (Decidable ((row side x.val).testBit y.val = true))

private theorem valid : ∀ b : Bool, (∀ x, ¬ r b x x) ∧
    (∀ x y z, r b x y → r b y z → r b x z) ∧
    (∀ x, x ≠ 0 → r b 0 x) ∧ (∀ x, x ≠ 1 → r b x 1) := by
  decide +kernel

def rotor (b : Bool) : BoundedCausalSet V where
  before := r b
  irrefl := (valid b).1
  trans := (valid b).2.1 _ _ _
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := 1
  bot_before := (valid b).2.2.1
  before_top := (valid b).2.2.2

instance (b : Bool) : DecidableRel (rotor b).before := inferInstanceAs (DecidableRel (r b))

theorem degrees : degreeProfile (r false) = degreeProfile (r true) := by
  have h : ∀ x, (outDeg (r false) x, inDeg (r false) x) =
      (outDeg (r true) x, inDeg (r true) x) := by decide +kernel
  unfold degreeProfile
  rw [show (fun x => (outDeg (r false) x, inDeg (r false) x)) =
    (fun x => (outDeg (r true) x, inDeg (r true) x)) from funext h]

/-- Each label is forced by its directed degrees and comparisons to earlier labels.
The final cyclic incidence is incompatible with this forced labeling. -/
theorem separated : ¬ IsoOrDual (r false) (r true) := by
  have refineLabels : ∀ x y : V, outDeg (r false) x = outDeg (r true) y →
      inDeg (r false) x = inDeg (r true) y →
      (∀ z : V, z < x → ((r false x z ↔ r true y z) ∧ (r false z x ↔ r true z y))) →
      x = y := by decide +kernel
  intro hIso
  unfold IsoOrDual at hIso
  rcases hIso with he | he
  · let e := Classical.choice he
    have fixed : ∀ x, e x = x := by
      intro x
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        apply Eq.symm
        apply refineLabels x (e x) (outDeg_congr e x) (inDeg_congr e x)
        intro z hz
        have h := ih z hz
        have hxz : r false x z ↔ r true (e x) (e z) := e.map_rel_iff'.symm
        have hzx : r false z x ↔ r true (e z) (e x) := e.map_rel_iff'.symm
        rw [h] at hxz hzx
        exact ⟨hxz, hzx⟩
    have h : r true (e 8) (e 15) := e.map_rel_iff'.mpr (by decide +kernel)
    rw [fixed, fixed] at h
    exact (by decide +kernel : ¬ r true 8 15) h
  · let e := Classical.choice he
    have h : ∀ y, outDeg (r false) 2 ≠ outDeg (flipRel (r true)) y := by decide +kernel
    exact h (e 2) (outDeg_congr e 2)

private def φInterval (x : V) : Equiv.Perm V :=
  if x = 8 then Equiv.swap 15 16 else if x = 9 then Equiv.swap 14 16 else
  if x = 10 then Equiv.swap 14 15 else Equiv.refl _

theorem intervals (k : ℕ) :
    intervalAbundance (r false) k = intervalAbundance (r true) k := by
  have h : ∀ x y, (r false x y ↔ r true x (φInterval x y)) ∧
      (r false x y → (intervalPoints (r false) x y).card =
        (intervalPoints (r true) x (φInterval x y)).card) := by decide +kernel
  have iff' (x y : V) :
      (r false x y ∧ (intervalPoints (r false) x y).card = k) ↔
      (r true x (φInterval x y) ∧ (intervalPoints (r true) x (φInterval x y)).card = k) := by
    rw [← (h x y).1]
    exact and_congr_right fun hr => by rw [(h x y).2 hr]
  unfold intervalAbundance
  apply Finset.card_bij (fun p _ => (p.1, φInterval p.1 p.2))
  · rintro ⟨x,y⟩ hp
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← iff'] using hp
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ he
    obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    exact Prod.ext rfl ((φInterval x).injective he')
  · rintro ⟨x,y⟩ hp
    obtain ⟨w,rfl⟩ := (φInterval x).surjective y
    refine ⟨(x,w), ?_, rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← iff'] using hp

private def adj (b : Bool) (x y : V) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧ (r b x y ∨ r b y x)

private instance (b : Bool) : DecidableRel (adj b) := fun x y => by unfold adj; infer_instance

theorem connected (b : Bool) : InteriorConnected (rotor b) := by
  have h : ∀ s x, 2 ≤ x → x = 2 ∨ adj s 2 x ∨ (∃ z, adj s 2 z ∧ adj s z x) ∨
      (adj s 2 11 ∧ adj s 11 3 ∧ adj s 3 x) := by decide +kernel
  have interior (x : V) : IsInterior (rotor b) x ↔ 2 ≤ x := by
    exact (show ∀ u : V, u ≠ 0 ∧ u ≠ 1 ↔ 2 ≤ u by decide +kernel) x
  have step {x y : V} (a : adj b x y) : interiorAdj (rotor b) x y :=
    ⟨(interior _).mpr a.1, (interior _).mpr a.2.1, a.2.2⟩
  have reach (x : V) (hx : IsInterior (rotor b) x) :
      Relation.ReflTransGen (interiorAdj (rotor b)) 2 x := by
    rcases h b x ((interior _).mp hx) with rfl | h' | ⟨z,u,v⟩ | ⟨u,v,w⟩
    · exact .refl
    · exact .single (step h')
    · exact .tail (.single (step u)) (step v)
    · exact .tail (.tail (.single (step u)) (step v)) (step w)
  have back {x y : V} (path : Relation.ReflTransGen (interiorAdj (rotor b)) x y) :
      Relation.ReflTransGen (interiorAdj (rotor b)) y x := by
    induction path with
    | refl => exact .refl
    | tail _ e ih =>
      exact (Relation.ReflTransGen.single (r := interiorAdj (rotor b))
        ⟨e.2.1, e.1, e.2.2.symm⟩).trans ih
  exact ⟨⟨2, (interior _).mpr le_rfl⟩, fun x y hx hy => (back (reach x hx)).trans (reach y hy)⟩

end DeckPaths



