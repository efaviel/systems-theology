import FCNineCover.Lanes
import FCNineCover.Degrees

/-! # Updating the first intersection count after replacing a single block -/

namespace ThreeProblems.FCNineCover

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def pairCount (w : Nat → Nat) (A : List Nat) : Nat :=
  (A.map (traceAt w A)).sum

theorem trace_cons (w : Nat → Nat) (a b : Nat) (A : List Nat) :
    traceAt w (a::A) b = w (a &&& b) + traceAt w A b := by simp [traceAt]

theorem pair_cons (w : Nat → Nat) (a : Nat) (A : List Nat) :
    pairCount w (a::A) = pairCount w A + 2*traceAt w A a + w (a &&& a) := by
  simp only [pairCount,List.map_cons,List.sum_cons,trace_cons]
  rw [show List.map (traceAt w (a::A)) A =
    A.map (fun b => w (b &&& a) + traceAt w A b) by
    apply List.map_congr_left
    intro b _
    rw [trace_cons,Nat.and_comm]]
  rw [List.sum_map_add]
  change _ + (traceAt w A a + _) = _
  omega

theorem trace_perm {A B : List Nat} (p : A.Perm B) (w : Nat → Nat) (b : Nat) :
    traceAt w A b = traceAt w B b := (p.map _).sum_eq

theorem pair_perm {A B : List Nat} (p : A.Perm B) (w : Nat → Nat) :
    pairCount w A = pairCount w B := by
  unfold pairCount
  rw [(p.map _).sum_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  exact trace_perm p w b

theorem pair_replace (w : Nat → Nat) (A : List Nat) (b g : Nat) (hb : b∈A) :
    pairCount w (g::A.erase b) = pairCount w A + 2*traceAt w A g + w (b&&&b) + w (g&&&g) -
      (2*traceAt w A b + 2*w (b&&&g)) := by
  have h := List.perm_cons_erase hb
  rw [pair_perm h w,trace_perm h w g,trace_perm h w b,pair_cons,pair_cons,trace_cons,trace_cons]
  omega

def pairValue {n : Nat} (F : Family (Fin n)) : Nat :=
  ∑ b ∈ F, ∑ a ∈ F, 32^(a∩b).card

def pair_invariant (n : Nat) (w : Nat → Nat)
    (weight : ∀ a b : Nat, a<2^n → b<2^n → w (a&&&b) = 32^(maskSet n (a&&&b)).card) :
    Invariant n where
  value := pairCount w
  agrees := by
    have value {A : List Nat} (good : Good n A) : pairCount w A = pairValue (unpack n A) := by
      unfold pairCount pairValue
      rw [← sum_masks A good]
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      rw [← sum_masks A good]
      unfold traceAt
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      rw [weight a b (good.2 a ha) (good.2 b hb),mask_inter]
    intro A B ha hb eqn
    obtain ⟨e,he⟩ := eqn
    rw [value ha,value hb,← he]
    simp [pairValue, rename, ← Finset.map_inter]

end ThreeProblems.FCNineCover
