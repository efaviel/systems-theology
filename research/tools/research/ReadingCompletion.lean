import DDF.Kernel.LogicEngine

/-!
# A fixed identification reading can support opposite completed verdicts

Keep a chosen reading of John 1 or Colossians 1. Vary the explicit
answers at Mark 13:32, Matthew 24:36 and John 14:28. Each endpoint goes
through the certified compiler with the current Stage 1 catalog.
-/

namespace ReadingCompletion

open DDF.Kernel

def kenosis : List String :=
  ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS",
   "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]

def agency : List String :=
  ["R.SYN.MARK.13.32.AGENT", "R.SYN.MATT.24.36.AGENT",
   "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]

def status (ids : List String) : Option VerdictStatus :=
  match compileCertifiedProfileFromReadings "probe" "" ids with
  | .error _ => none
  | .ok p => some (evalHinge3 p).status

def switches (id : String) : Prop :=
  status [id] = none ∧ status (id :: kenosis) = some .creatorFavored ∧
  status (id :: agency) = some .commissionedAgentFavored

set_option maxRecDepth 32768 in
theorem john : switches "R.GA.JOHN1.CREATOR_LOGOS" := by
  unfold switches
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 32768 in
theorem colossians : switches "R.ER.COL1.CREATOR_SUPREMACY" := by
  unfold switches
  repeat' apply And.intro
  all_goals decide +kernel

def joint : List String :=
  ["R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION",
   "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS"]

def localStatus (ids : List String) : Option VerdictStatus :=
  match compileCertifiedProfileFromReadings "probe" "" ids standardPhilologyDossiers
      .standard .passageSpecific with
  | .error _ => none
  | .ok p => some (evalHinge3 p).status

set_option maxRecDepth 32768 in
/-- Hold the two synoptic declarations fixed. Changing only the John 14
declaration moves the model from a strict preference to a tie. -/
theorem one_declaration :
    status (joint ++ kenosis) = none ∧
    localStatus (joint ++ kenosis) = some .creatorFavored ∧
    localStatus (joint ++ ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS",
      "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]) = some .tied ∧
    localStatus (joint ++ agency) = some .commissionedAgentFavored := by
  repeat' apply And.intro
  all_goals decide +kernel

#print axioms one_declaration
#print axioms john
#print axioms colossians

/-- Read the bits in the order Mark 13, Matthew 24, John 14. The first
two bits select the agent reading and the last selects the ontological
reading. The John 1 reading remains fixed across all eight submissions. -/
def johnPanel (m t j : Bool) : List String :=
  ["R.GA.JOHN1.CREATOR_LOGOS",
    if m then "R.SYN.MARK.13.32.AGENT" else "R.SYN.MARK.13.32.KENOSIS",
    if t then "R.SYN.MATT.24.36.AGENT" else "R.SYN.MATT.24.36.KENOSIS",
    if j then "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION" else "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- Fixing any two declarations and varying odd or even parity gives the
same pair table. Only the two constant triples are accepted globally.
In the local account only the two Synoptic declarations must agree. -/
theorem matched_backgrounds (m t j : Bool) :
    status (johnPanel m t j) =
      (if m = t ∧ t = j then some (if m then .commissionedAgentFavored else .creatorFavored)
       else none) ∧
    localStatus (johnPanel m t j) =
      (if m = t then some (if m || j then .commissionedAgentFavored else .creatorFavored)
       else none) := by
  cases m <;> cases t <;> cases j <;> constructor <;> decide +kernel

#print axioms matched_backgrounds

end ReadingCompletion
