import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Reality.TimeCausationAndPersistence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Measure.Count

/-!
# Ranked governance repairs and reachability certificates

A repair must preserve the register's rank, supply the required direct edge and
cover the public obligations by positive paths. The finite example below has
89 vertices and compares the historical, registered and revised edge lists.
-/

namespace DDF.FormalTests.ClaimGraphRevisedGovernanceModel

open DDF.Foundations.CausalGraphsAndProvenance
open DDF.Reality.TimeCausationAndPersistence

section Repairs

variable {V : Type*}

def ExtendedEdge (G : RankedDAG V) (extra : Finset (V × V)) (a b : V) : Prop :=
  G.edges a b ∨ (a, b) ∈ extra

def RankCompatible (G : RankedDAG V) (extra : Finset (V × V)) : Prop :=
  ∀ e ∈ extra, G.rank e.1 < G.rank e.2

structure RepairContract (G : RankedDAG V) (required : V × V)
    (obligations extra : Finset (V × V)) : Prop where
  advances : RankCompatible G extra
  direct : ExtendedEdge G extra required.1 required.2
  covers : ∀ p ∈ obligations, Relation.TransGen (ExtendedEdge G extra) p.1 p.2

/-- Strict rank increase rules out cycles that mix existing and proposed edges. -/
theorem RepairContract.acyclic {G : RankedDAG V} {required obligations extra}
    (h : RepairContract G required obligations extra) (v : V) :
    ¬ Relation.TransGen (ExtendedEdge G extra) v v := by
  intro path
  refine lt_irrefl (G.rank v) (rank_lt_of_transGen G.rank ?_ path)
  intro a b edge
  exact edge.elim (G.rank_lt a b) (h.advances (a, b))

/-- Exact outgoing edge correspondence lifts to positive paths. Injective labels
identify the final vertex, and every step from a labeled vertex stays in the image. -/
theorem printed_route_iff {Code : Type*} (G : RankedDAG V) (code : V → Code)
    (unique : Function.Injective code) (step : Code → Code → Prop)
    (outgoing : ∀ v y, step (code v) y ↔ ∃ w, G.edges v w ∧ code w = y) (a b : V) :
    Relation.TransGen step (code a) (code b) ↔ G.Pos a b := by
  constructor
  · have liftPath {y} (p : Relation.TransGen step (code a) y) :
        ∃ w, code w = y ∧ G.Pos a w := by
      induction p with
      | single edge =>
        obtain ⟨w, hop, rfl⟩ := (outgoing a _).1 edge
        exact ⟨w, rfl, .single hop⟩
      | tail _ edge ih =>
        obtain ⟨v, rfl, path⟩ := ih
        obtain ⟨w, hop, rfl⟩ := (outgoing v _).1 edge
        exact ⟨w, rfl, path.tail hop⟩
    intro route
    obtain ⟨w, equal, path⟩ := liftPath route
    exact unique equal ▸ path
  · exact Relation.TransGen.lift code (fun v w hop => (outgoing v _).2 ⟨w, hop, rfl⟩) a b

end Repairs

/-! ## Exact reachability certificates

A vertex has its own bit and inherits every bit present at an immediate parent.
Rank induction proves this equation characterizes reachability for any injective
index and complete edge list, independently of how the rows were produced.
-/

section Certificates

variable {V : Type*}

private def parents [DecidableEq V] (es : List (V × V)) (b : V) : List V :=
  (es.filter fun e => e.2 == b).map Prod.fst

private theorem mem_parents [DecidableEq V] (es : List (V × V)) (p b : V) :
    p ∈ parents es b ↔ (p, b) ∈ es := by
  simp only [parents, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨edge, rfl⟩, rfl⟩
    exact edge
  · intro edge
    exact ⟨(p, b), ⟨edge, rfl⟩, rfl⟩

private def mergeRows (row : V → ℕ) (seed : ℕ) : List V → ℕ
  | [] => seed
  | p :: ps => row p ||| mergeRows row seed ps

private theorem mergeRows_spec (row : V → ℕ) (seed i : ℕ) (ps : List V) :
    (mergeRows row seed ps).testBit i = true ↔
      seed.testBit i = true ∨ ∃ p ∈ ps, (row p).testBit i = true := by
  induction ps with
  | nil => simp [mergeRows]
  | cons p ps ih =>
    simp only [mergeRows, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    aesop

def rowEquation [DecidableEq V] (index : V → ℕ) (es : List (V × V)) (row : V → ℕ) (b : V) : Bool :=
  row b == mergeRows row (2 ^ index b) (parents es b)

theorem certificate_exact [DecidableEq V] (G : RankedDAG V) (index : V → ℕ)
    (unique : Function.Injective index) (es : List (V × V))
    (listed : ∀ a b, G.edges a b ↔ (a, b) ∈ es) (row : V → ℕ)
    (checked : ∀ b, rowEquation index es row b = true) (a b : V) :
    (row b).testBit (index a) = true ↔ G.Reach a b := by
  induction b using G.wellFounded.induction with
  | h b ih =>
    have eqn := beq_iff_eq.mp (checked b)
    rw [show row b = _ from eqn, mergeRows_spec, Nat.testBit_two_pow, decide_eq_true_eq,
      unique.eq_iff]
    constructor
    · rintro (rfl | ⟨p, hp, bit⟩)
      · exact .refl
      · have edge := (listed p b).2 ((mem_parents es p b).1 hp)
        exact ((ih p edge).1 bit).tail edge
    · intro path
      rcases path.cases_tail with same | ⟨p, prefixPath, edge⟩
      · exact Or.inl same
      · exact Or.inr ⟨p, (mem_parents es p b).2 ((listed p b).1 edge), (ih p edge).2 prefixPath⟩

end Certificates

/-! ## Finite governance register

The following identifiers, edges and ranks are literal test data. The three
edge lists share the same vertex keys, including all lettered variants.
-/

inductive ClaimId where
  | M0 | M1
  | T0 | T1 | T2 | T3 | T4 | T5
  | C1 | C2 | C2A | C2B | C2C | C3 | C4 | C5 | C6
  | C7 | C8 | C8A | C8B | C9 | C9A | C9B | C9C
  | C10 | C11 | C12 | C12A | C12B | C13 | C13A | C14 | C15 | C15A
  | C54 | C55 | C56 | C56A | C57 | C58 | C59 | C60 | C61 | C62 | C63 | C64 | C65 | C66
  | C16 | C17 | C17A | C18 | C19 | C20 | C21 | C22 | C23 | C24 | C25 | C25A
  | C26 | C27 | C28 | C29 | C30 | C31 | C32 | C33 | C34 | C35 | C36 | C37 | C38
  | C39 | C40 | C41
  | C42 | C43 | C44 | C45 | C46 | C47 | C48 | C49 | C50 | C51 | C52 | C53
  deriving DecidableEq, Repr

def allClaims : List ClaimId :=
  [ .M0, .M1,
    .T0, .T1, .T2, .T3, .T4, .T5,
    .C1, .C2, .C2A, .C2B, .C2C, .C3, .C4, .C5, .C6,
    .C7, .C8, .C8A, .C8B, .C9, .C9A, .C9B, .C9C,
    .C10, .C11, .C12, .C12A, .C12B, .C13, .C13A, .C14, .C15, .C15A,
    .C54, .C55, .C56, .C56A, .C57, .C58, .C59, .C60, .C61, .C62, .C63, .C64, .C65, .C66,
    .C16, .C17, .C17A, .C18, .C19, .C20, .C21, .C22, .C23, .C24, .C25, .C25A,
    .C26, .C27, .C28, .C29, .C30, .C31, .C32, .C33, .C34, .C35, .C36, .C37, .C38,
    .C39, .C40, .C41,
    .C42, .C43, .C44, .C45, .C46, .C47, .C48, .C49, .C50, .C51, .C52, .C53 ]

theorem allClaims_count : allClaims.length = 89 := by decide

theorem allClaims_complete (c : ClaimId) : c ∈ allClaims := by
  cases c <;> decide

instance : Fintype ClaimId := ⟨allClaims.toFinset, fun c => List.mem_toFinset.mpr (allClaims_complete c)⟩

abbrev Edge := ClaimId × ClaimId

def baselineEdges : List Edge :=
  [ (.C12, .C12A), (.C12A, .C12B),
    (.C12, .C54), (.C54, .C55), (.C54, .C56), (.C56, .C56A),
    (.C56, .C57), (.C56, .C58), (.C54, .C59), (.C59, .C60),
    (.C55, .C61), (.C58, .C61), (.C61, .C62), (.C61, .C63),
    (.C63, .C64), (.C57, .C65), (.C61, .C65), (.C59, .C66), (.C60, .C66),

    (.M0, .M1), (.C1, .C4), (.C1, .C6), (.C1, .C16), (.C1, .C27),

    (.T0, .T1), (.T1, .T2), (.T2, .T3), (.T2, .T5),
    (.T2, .C2), (.T2, .C2C), (.T2, .C3), (.C3, .T5),
    (.C2, .C2A), (.T5, .C2A), (.C2, .C2B), (.C2, .C4),
    (.C4, .C5), (.C5, .C2B), (.C4, .C27), (.C5, .C27),
    (.T3, .C8A), (.C7, .C8A), (.C8, .C8A),
    (.T3, .C8B), (.C7, .C8B), (.C8, .C8B),
    (.C8A, .C66),

    (.C2A, .C9), (.C9, .C9A), (.C9A, .C9B), (.C9A, .C9C),
    (.C3, .C11), (.C61, .C11), (.C11, .C10), (.C63, .C10), (.C64, .C10),
    (.C10, .C13), (.C12A, .C13), (.C13, .C13A), (.C5, .C13A), (.C13, .C14),

    (.C16, .C17), (.C16, .C17A), (.C2C, .C17A),
    (.C16, .C18), (.C16, .C19), (.C16, .C20),
    (.C16, .C21), (.C20, .C21),
    (.C16, .C22), (.C20, .C22),
    (.C16, .C23), (.C8, .C23), (.C8A, .C23),
    (.C16, .C24), (.T4, .C24),
    (.C16, .C25), (.C25, .C25A),

    (.C8A, .C26), (.C8B, .C26), (.C9, .C26), (.C10, .C26),
    (.C26, .C27),
    (.C7, .C28), (.C8, .C28), (.C16, .C28),
    (.C9B, .C29), (.C16, .C29), (.C28, .C29),
    (.C8A, .C30), (.C9C, .C30), (.C26, .C30),
    (.C7, .C31), (.C9, .C31), (.C13A, .C31),
    (.C4, .C32), (.C5, .C32), (.C25A, .C32),
    (.C4, .C33), (.C5, .C33), (.C13A, .C33), (.C26, .C33),
    (.C20, .C34), (.C16, .C34),
    (.C1, .C35), (.C2A, .C35),
    (.C25A, .C36), (.C11, .C36),
    (.C36, .C37), (.C26, .C37),
    (.C20, .C38), (.C9C, .C38),

    (.C8, .C15), (.C11, .C15), (.C15A, .C15),
    (.C15, .C39), (.C15A, .C39), (.C21, .C39), (.C26, .C39),
    (.C37, .C39), (.C63, .C39), (.C64, .C39), (.C65, .C39),
    (.C10, .C40), (.C39, .C40), (.C2A, .C41),

    (.C33, .C42), (.C40, .C42), (.C39, .C42),
    (.C7, .C43), (.C42, .C43),
    (.C33, .C44), (.C41, .C44), (.C56, .C44),
    (.C33, .C45), (.C44, .C45), (.C56A, .C45), (.C39, .C45),
    (.C26, .C46), (.C40, .C46),
    (.C26, .C47), (.C33, .C47),
    (.C7, .C48), (.C33, .C48), (.C40, .C48),
    (.C35, .C49), (.C40, .C49),
    (.C8, .C50), (.C28, .C50), (.C40, .C50),
    (.C34, .C51), (.C38, .C51), (.C42, .C51),
    (.C7, .C52), (.C8, .C52), (.C15, .C52), (.C28, .C52),
    (.C5, .C53), (.C24, .C53), (.C32, .C53), (.C33, .C53) ]

def publicUseEdges : List Edge :=
  [ (.C33, .C46), (.C33, .C49), (.C33, .C50), (.C33, .C52),
    (.C40, .C44), (.C40, .C47), (.C40, .C52), (.C40, .C53),
    (.C41, .C42), (.C41, .C46), (.C41, .C47), (.C41, .C48),
    (.C41, .C49), (.C41, .C50), (.C41, .C52), (.C41, .C53) ]

def dependencyEdges := baselineEdges ++ publicUseEdges

def topoRank : ClaimId → Nat
  | .M0 => 1 | .M1 => 2
  | .T0 => 1 | .T1 => 2 | .T2 => 3 | .T3 => 4 | .T4 => 4
  | .C1 => 1 | .C12 => 1 | .C7 => 2 | .C8 => 2 | .C15A => 2 | .C16 => 2
  | .C2 => 4 | .C2C => 4 | .C3 => 4 | .C12A => 4 | .C54 => 4
  | .T5 => 5 | .C4 => 5 | .C6 => 5 | .C8A => 5 | .C8B => 5 | .C12B => 5
  | .C17 => 5 | .C17A => 5 | .C18 => 5 | .C19 => 5 | .C20 => 5 | .C24 => 5 | .C25 => 5
  | .C55 => 5 | .C56 => 5 | .C59 => 5
  | .C2A => 6 | .C5 => 6 | .C21 => 6 | .C22 => 6 | .C23 => 6 | .C25A => 6 | .C28 => 6
  | .C34 => 6 | .C56A => 6 | .C57 => 6 | .C58 => 6 | .C60 => 6
  | .C2B => 7 | .C9 => 7 | .C35 => 7 | .C41 => 7 | .C61 => 7 | .C66 => 7
  | .C9A => 8 | .C11 => 8 | .C62 => 8 | .C63 => 8 | .C65 => 8
  | .C9B => 9 | .C9C => 9 | .C15 => 9 | .C36 => 9 | .C64 => 9
  | .C10 => 10 | .C29 => 10 | .C38 => 10
  | .C13 => 11 | .C26 => 11
  | .C13A => 12 | .C14 => 12 | .C27 => 12 | .C30 => 12 | .C32 => 12 | .C37 => 12
  | .C31 => 13 | .C33 => 13 | .C39 => 13
  | .C40 => 14 | .C44 => 15
  | .C42 => 15 | .C45 => 16 | .C46 => 15 | .C47 => 15 | .C48 => 15
  | .C49 => 15 | .C50 => 15 | .C52 => 15 | .C53 => 15
  | .C43 => 16 | .C51 => 16

def publicSuppliers : List ClaimId := [.C4, .C5, .C26, .C33, .C40, .C41, .C15, .C39]

def publicApplications : List ClaimId :=
  [.C42, .C43, .C44, .C45, .C46, .C47, .C48, .C49, .C50, .C51, .C52, .C53]

def individualObligations : List Edge :=
  publicSuppliers.flatMap fun s => publicApplications.map fun a => (s, a)

def benefitEdge : Edge := (.C16, .C27)

def revisedDependencyEdges : List Edge := dependencyEdges ++ [benefitEdge]

abbrev revisedTopoRank := topoRank

theorem revised_edges_increase_rank :
    revisedDependencyEdges.all (fun e => decide (revisedTopoRank e.1 < revisedTopoRank e.2)) =
      true := by decide

def revisedClaimDAG : RankedDAG ClaimId where
  edges a b := (a, b) ∈ revisedDependencyEdges
  rank := revisedTopoRank
  rank_lt a b h := of_decide_eq_true (List.all_eq_true.mp revised_edges_increase_rank (a, b) h)

instance : DecidableRel revisedClaimDAG.edges := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ revisedDependencyEdges))

abbrev DirectDep (a b : ClaimId) := (a, b) ∈ dependencyEdges

def claimDAG : RankedDAG ClaimId where
  edges := DirectDep
  rank := revisedTopoRank
  rank_lt _ _ edge := revisedClaimDAG.rank_lt _ _ (List.mem_append_left _ edge)

instance : DecidableRel claimDAG.edges := fun a b => inferInstanceAs (Decidable (DirectDep a b))

abbrev DepPath := claimDAG.Pos

def baselineDAG : RankedDAG ClaimId where
  edges a b := (a, b) ∈ baselineEdges
  rank := revisedTopoRank
  rank_lt _ _ edge := claimDAG.rank_lt _ _ (List.mem_append_left _ edge)

theorem revised_claim_graph_acyclic (c : ClaimId) : ¬ revisedClaimDAG.Pos c c :=
  revisedClaimDAG.acyclic c

theorem revised_edge_iff (a b : ClaimId) :
    revisedClaimDAG.edges a b ↔ DirectDep a b ∨ (a = .C16 ∧ b = .C27) := by
  change (a, b) ∈ dependencyEdges ++ [benefitEdge] ↔ _
  simp [benefitEdge, DirectDep]

theorem registered_path_survives {a b : ClaimId} (h : DepPath a b) : revisedClaimDAG.Pos a b :=
  Relation.TransGen.mono (fun x y e => (revised_edge_iff x y).2 (.inl e)) a b h

theorem historical_reach_survives {a b : ClaimId} (h : baselineDAG.Reach a b) :
    revisedClaimDAG.Reach a b :=
  Relation.ReflTransGen.mono (fun _ _ e => List.mem_append_left _ (List.mem_append_left _ e))
    a b h

private theorem index_injective : Function.Injective ClaimId.ctorIdx := by
  have decode (a : ClaimId) : allClaims[a.ctorIdx]? = some a := by cases a <;> rfl
  intro a b h
  exact Option.some.inj ((decode a).symm.trans (h ▸ decode b))

/-- Compute candidate rows once in rank order. Only their checked equations
are used in proofs, so the correctness argument is independent of this algorithm. -/
private def makeRows (es : List Edge) : List ℕ := Id.run do
  let mut rows := Array.replicate allClaims.length 0
  for b in allClaims.mergeSort (fun p q => topoRank p ≤ topoRank q) do
    let row := mergeRows (fun p => rows[p.ctorIdx]!) (2 ^ b.ctorIdx) (parents es b)
    rows := rows.set! b.ctorIdx row
  return rows.toList

private def baselineRows : List ℕ := by_elab return Lean.toExpr (makeRows baselineEdges)
private def registeredRows : List ℕ := by_elab return Lean.toExpr (makeRows dependencyEdges)
private def revisedRows : List ℕ := by_elab return Lean.toExpr (makeRows revisedDependencyEdges)

private def baselineRow (b : ClaimId) := baselineRows[b.ctorIdx]!
private def registeredRow (b : ClaimId) := registeredRows[b.ctorIdx]!
private def revisedRow (b : ClaimId) := revisedRows[b.ctorIdx]!

set_option maxRecDepth 4096 in
private theorem baseline_equations :
    allClaims.all (rowEquation ClaimId.ctorIdx baselineEdges baselineRow) = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem registered_equations :
    allClaims.all (rowEquation ClaimId.ctorIdx dependencyEdges registeredRow) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem revised_equations :
    allClaims.all (rowEquation ClaimId.ctorIdx revisedDependencyEdges revisedRow) = true := by decide +kernel

private theorem checked_bit (G : RankedDAG ClaimId) (es : List Edge)
    (listed : ∀ a b, G.edges a b ↔ (a, b) ∈ es) (row : ClaimId → ℕ)
    (checked : allClaims.all (rowEquation ClaimId.ctorIdx es row) = true) (s t : ClaimId) :
    (row t).testBit s.ctorIdx = true ↔ G.Reach s t :=
  certificate_exact G _ index_injective es listed row
    (fun b => List.all_eq_true.mp checked b (allClaims_complete b)) s t

private theorem baseline_bit (s t : ClaimId) :
    (baselineRow t).testBit s.ctorIdx = true ↔ baselineDAG.Reach s t :=
  checked_bit baselineDAG baselineEdges (fun _ _ => Iff.rfl) baselineRow baseline_equations s t

private theorem revised_bit (s t : ClaimId) :
    (revisedRow t).testBit s.ctorIdx = true ↔ revisedClaimDAG.Reach s t :=
  checked_bit revisedClaimDAG revisedDependencyEdges (fun _ _ => Iff.rfl) revisedRow revised_equations s t

private def positiveBit (row : ClaimId → ℕ) (s t : ClaimId) : Bool :=
  (row t).testBit s.ctorIdx && s != t

private theorem positiveBit_exact (G : RankedDAG ClaimId) (row : ClaimId → ℕ)
    (exactRow : ∀ s t, (row t).testBit s.ctorIdx = true ↔ G.Reach s t) (s t : ClaimId) :
    positiveBit row s t = true ↔ G.Pos s t := by
  simp [positiveBit, G.pos_iff_reach_ne, exactRow]

private theorem registered_positive_bit (s t : ClaimId) :
    positiveBit registeredRow s t = true ↔ DepPath s t :=
  positiveBit_exact claimDAG registeredRow
    (checked_bit claimDAG dependencyEdges (fun _ _ => Iff.rfl) registeredRow registered_equations) s t

def publicPairs : Finset Edge := publicSuppliers.toFinset ×ˢ publicApplications.toFinset

private theorem mem_individualObligations (e : Edge) :
    e ∈ individualObligations ↔ e ∈ publicPairs := by
  obtain ⟨s, t⟩ := e
  simp [individualObligations, publicPairs]

set_option maxRecDepth 4096 in
private theorem registered_public_paths (p : Edge) (hp : p ∈ publicPairs) : DepPath p.1 p.2 := by
  have checked : individualObligations.all (fun e => positiveBit registeredRow e.1 e.2) = true := by
    decide +kernel
  exact (registered_positive_bit ..).1 (List.all_eq_true.mp checked p ((mem_individualObligations p).2 hp))

def baselineMissing := individualObligations.filter fun e => !positiveBit baselineRow e.1 e.2

theorem baseline_missing_iff (e : Edge) :
    e ∈ baselineMissing ↔ e ∈ publicPairs ∧ ¬ baselineDAG.Pos e.1 e.2 := by
  simp only [baselineMissing, List.mem_filter, mem_individualObligations, Bool.not_eq_true',
    Bool.eq_false_iff]
  exact and_congr_right fun _ => not_congr (positiveBit_exact baselineDAG _ baseline_bit e.1 e.2)

/-- The two special cases have different roles. The science test is a separate obligation. -/
theorem all_96_public_use_paths_verified :
    publicPairs.card = 96 ∧ (∀ e ∈ publicPairs, revisedClaimDAG.Pos e.1 e.2) ∧
    revisedClaimDAG.Pos .C39 .C44 ∧ revisedClaimDAG.Pos .C16 .C27 := by
  refine ⟨by rw [publicPairs, Finset.card_product]; decide, ?_, ?_, .single (by decide)⟩
  · exact fun e he => registered_path_survives (registered_public_paths e he)
  · exact (Relation.TransGen.single (show revisedClaimDAG.edges .C39 .C40 by decide)).tail
      (show revisedClaimDAG.edges .C40 .C44 by decide)

/-- The historical graph fails at 39 to 44. The registered graph already covers
every public pair, but is a countermodel to the benefit-test obligation. -/
theorem repair_witnesses :
    ¬ baselineDAG.Pos .C39 .C44 ∧ ¬ DepPath .C16 .C27 ∧
    ¬ revisedClaimDAG.edges .C39 .C44 ∧ benefitEdge ∉ publicPairs := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · rw [← positiveBit_exact baselineDAG _ baseline_bit]
    decide
  · rw [← registered_positive_bit]
    decide

/-- Admissible additions to the registered graph, with its published rank fixed. -/
abbrev SatisfiesRepair (extra : Finset Edge) : Prop :=
  RepairContract claimDAG benefitEdge publicPairs extra

/-- All public paths already exist. The benefit edge is necessary and sufficient
among additions that respect the register's rank. -/
theorem least_repair (extra : Finset Edge) :
    SatisfiesRepair extra ↔ {benefitEdge} ⊆ extra ∧ RankCompatible claimDAG extra := by
  have absent : ¬ DirectDep .C16 .C27 := by decide
  constructor
  · intro h
    exact ⟨Finset.singleton_subset_iff.mpr (h.direct.resolve_left absent), h.advances⟩
  · rintro ⟨includes, advances⟩
    refine ⟨advances, Or.inr (Finset.singleton_subset_iff.mp includes), ?_⟩
    intro p hp
    exact Relation.TransGen.mono (fun _ _ e => Or.inl e) _ _ (registered_public_paths p hp)

/-- The least repair is itself admissible. -/
theorem benefit_is_least_repair : IsLeast {extra | SatisfiesRepair extra} {benefitEdge} := by
  constructor
  · apply (least_repair _).2
    refine ⟨Finset.Subset.rfl, ?_⟩
    intro e he
    obtain rfl := Finset.mem_singleton.mp he
    decide
  · exact fun extra h => ((least_repair extra).1 h).1

/-- The extra self-loop invalidates the repair even with the benefit edge in place. -/
theorem benefit_with_self_loop_rejected :
    ¬ SatisfiesRepair (insert (.C16, .C16) {benefitEdge}) := by
  intro h
  exact h.acyclic .C16 (.single (Or.inr (Finset.mem_insert_self ..)))

set_option maxRecDepth 4096 in
theorem repair_inventory :
    baselineEdges.length = 161 ∧ dependencyEdges.length = 177 ∧
    revisedDependencyEdges.length = 178 ∧ revisedDependencyEdges.Nodup ∧
    individualObligations.length - baselineMissing.length = 61 := by
  decide +kernel

/-! ## Minimal direct public links from the historical transcription

Here an eligible public addition goes from one of the eight named suppliers
to one of the twelve applications. For each of the 16 registered additions,
allow every eligible link except that one. A closed set separates its
endpoints even in this maximal competing extension.
-/

def historicalWith (extra : Finset Edge) (a b : ClaimId) : Prop :=
  (a, b) ∈ baselineEdges ++ [benefitEdge] ∨ (a, b) ∈ extra

/-- Every eligible public addition already has a positive path in the register,
so it strictly increases rank even when treated as a direct historical addition. -/
theorem historical_repair_acyclic (extra : Finset Edge) (eligible : extra ⊆ publicPairs)
    (c : ClaimId) : ¬ Relation.TransGen (historicalWith extra) c c := by
  intro path
  refine lt_irrefl (revisedTopoRank c) (rank_lt_of_transGen revisedTopoRank ?_ path)
  intro a b edge
  rcases edge with listed | added
  · rcases List.mem_append.mp listed with old | benefit
    · exact baselineDAG.rank_lt _ _ old
    · exact revisedClaimDAG.rank_lt _ _ (List.mem_append_right _ benefit)
  · exact claimDAG.rank_lt_of_path (registered_public_paths _ (eligible added))

private def exceptOne (e : Edge) : List Edge :=
  (baselineEdges ++ [benefitEdge]) ++ individualObligations.filter (· != e)

private def cut (e : Edge) (c : ClaimId) : Bool :=
  c == e.1 || (publicApplications.contains c && c != e.2)

set_option maxRecDepth 4096 in
private theorem historical_cuts :
    publicUseEdges.all (fun e => decide (e ∈ publicPairs) && cut e e.1 && !cut e e.2 &&
      (exceptOne e).all (fun p => !cut e p.1 || cut e p.2)) = true := by decide +kernel

theorem least_historical_public_repair (extra : Finset Edge) (eligible : extra ⊆ publicPairs) :
    (∀ e ∈ publicPairs, Relation.TransGen (historicalWith extra) e.1 e.2) ↔
      publicUseEdges.toFinset ⊆ extra := by
  constructor
  · intro covers e he
    have checks := List.all_eq_true.mp historical_cuts e (List.mem_toFinset.mp he)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checks
    obtain ⟨⟨⟨pair, source⟩, target⟩, boundary⟩ := checks
    by_contra missing
    have closed : ForwardClosed (historicalWith extra) (fun c => cut e c = true) := by
      intro a b inside edge
      have listed : (a, b) ∈ exceptOne e := by
        rcases edge with old | add
        · exact List.mem_append_left _ old
        · have member := (mem_individualObligations (a, b)).2 (eligible add)
          have different : (a, b) ≠ e := fun same => missing (same ▸ add)
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨member, by simpa using different⟩)
      simpa [inside] using List.all_eq_true.mp boundary (a, b) listed
    exact closedCone_isolation closed source (by simp [target]) (covers e pair)
  · intro includes e pair
    apply Relation.TransGen.mono (r := revisedClaimDAG.edges) _ _ _
      (all_96_public_use_paths_verified.2.1 e pair)
    intro a b edge
    rcases (revised_edge_iff a b).1 edge with old | ⟨rfl, rfl⟩
    · rcases List.mem_append.mp old with historical | publicLink
      · exact Or.inl (List.mem_append_left _ historical)
      · exact Or.inr (includes (List.mem_toFinset.mpr publicLink))
    · exact Or.inl (List.mem_append_right _ List.mem_cons_self)

/-! ## Isolation and the complete historical comparison -/

def cone56A : ClaimId → Bool
  | .C56A | .C45 => true
  | _ => false

def revisedCone21 (c : ClaimId) : Bool :=
  [.C21, .C39, .C40].contains c || publicApplications.contains c

def revisedCone15A (c : ClaimId) : Bool :=
  [.C15A, .C15, .C39, .C40].contains c || publicApplications.contains c

private theorem cone_exact (s : ClaimId) (cone : ClaimId → Bool)
    (checked : allClaims.all (fun c => cone c == (revisedRow c).testBit s.ctorIdx) = true)
    (c : ClaimId) : cone c = true ↔ revisedClaimDAG.Reach s c := by
  rw [beq_iff_eq.mp (List.all_eq_true.mp checked c (allClaims_complete c)), revised_bit]

theorem revised_cone56A_exact (c : ClaimId) : cone56A c = true ↔ revisedClaimDAG.Reach .C56A c :=
  cone_exact .C56A cone56A (by decide +kernel) c

theorem revised_cone21_exact (c : ClaimId) :
    revisedCone21 c = true ↔ revisedClaimDAG.Reach .C21 c :=
  cone_exact .C21 revisedCone21 (by decide +kernel) c

theorem revised_cone15A_exact (c : ClaimId) :
    revisedCone15A c = true ↔ revisedClaimDAG.Reach .C15A c :=
  cone_exact .C15A revisedCone15A (by decide +kernel) c

/-- This excludes every core card, including the lettered variants. The reverse
implication exhibits the one genuine dependency outside the core. -/
theorem revised_conquest_56A_isolated_from_core (c : ClaimId) :
    revisedClaimDAG.Pos .C56A c ↔ c = .C45 := by
  rw [revisedClaimDAG.pos_iff_reach_ne, ← revised_cone56A_exact]
  cases c <;> decide

/-- Each row lists the destinations gained by one root, relative to the 161 edges.
Roots sharing the same difference are grouped together. -/
def gainedTargets : ClaimId → List ClaimId
  | .T3 | .T5 | .C2 | .C2A | .C8A | .C8B | .C9 | .C10 | .C63 | .C64 | .C26 => [.C52]
  | .C4 | .C5 | .C12A | .C13 | .C13A | .C33 => [.C46, .C49, .C50, .C52]
  | .C15 | .C15A => [.C44, .C47, .C53]
  | .C57 | .C65 | .C20 | .C21 | .C36 | .C37 | .C39 => [.C44, .C47, .C52, .C53]
  | .C16 => [.C27, .C44, .C47]
  | .C25 | .C25A => [.C44, .C47, .C52]
  | .C40 => [.C44, .C45, .C47, .C52, .C53]
  | .C41 => [.C42, .C43, .C46, .C47, .C48, .C49, .C50, .C51, .C52, .C53]
  | _ => []

set_option maxRecDepth 4096 in
private theorem gains_checked :
    allClaims.all (fun s => allClaims.all (fun t => (gainedTargets s).contains t ==
      ((revisedRow t).testBit s.ctorIdx && !(baselineRow t).testBit s.ctorIdx))) = true := by
  decide +kernel

theorem gained_targets_exact (s t : ClaimId) :
    t ∈ gainedTargets s ↔ revisedClaimDAG.Reach s t ∧ ¬ baselineDAG.Reach s t := by
  have row := List.all_eq_true.mp gains_checked s (allClaims_complete s)
  have entry := beq_iff_eq.mp (List.all_eq_true.mp row t (allClaims_complete t))
  rw [← List.contains_iff_mem, entry, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    revised_bit]
  exact and_congr_right fun _ => not_congr (baseline_bit s t)

theorem changed_roots_and_pairs :
    (allClaims.filter (fun s => !(gainedTargets s).isEmpty)).length = 31 ∧
    (allClaims.map (fun s => (gainedTargets s).length)).sum = 93 ∧
    (∀ s, (gainedTargets s).Nodup) := by
  refine ⟨by decide, by decide, ?_⟩
  intro s
  cases s <;> decide

set_option maxRecDepth 4096 in
private theorem registered_sink_27 (e : Edge) (he : e ∈ dependencyEdges) : e.1 ≠ .C27 := by
  have checked : dependencyEdges.all (fun p => p.1 != .C27) = true := by decide +kernel
  simpa using List.all_eq_true.mp checked e he

/-- The registered graph adds one last pair on enabling the benefit test. In particular,
card 1 already reaches card 27 even though it is upstream of card 16. -/
theorem benefit_only_new_path (a b : ClaimId) :
    revisedClaimDAG.Pos a b ↔ DepPath a b ∨ (a = .C16 ∧ b = .C27) := by
  have parents16 : ∀ p, DirectDep p .C16 → p = .C1 := by
    intro p hp
    have list : parents dependencyEdges .C16 = [.C1] := by decide
    simpa [list] using (mem_parents dependencyEdges p .C16).2 hp
  have source1 : ∀ p, ¬ DirectDep p .C1 := by
    intro p hp
    have list : parents dependencyEdges .C1 = [] := by decide
    simpa [list] using (mem_parents dependencyEdges p .C1).2 hp
  have to16 {p : ClaimId} (path : DepPath p .C16) : p = .C1 := by
    obtain ⟨q, prefixPath, last⟩ := Relation.TransGen.tail'_iff.mp path
    obtain rfl := parents16 q last
    rcases prefixPath.cases_tail with same | ⟨q, _, edge⟩
    · exact same.symm
    · exact (source1 q edge).elim
  constructor
  · intro path
    induction path with
    | single edge => exact ((revised_edge_iff ..).1 edge).imp_left .single
    | tail _ last ih =>
      rcases (revised_edge_iff ..).1 last with old | ⟨rfl, rfl⟩
      · rcases ih with path | ⟨rfl, rfl⟩
        · exact .inl (path.tail old)
        · exact (registered_sink_27 _ old rfl).elim
      · rcases ih with path | ⟨_, impossible⟩
        · obtain rfl := to16 path
          exact .inl (.single (by decide))
        · cases impossible
  · rintro (old | ⟨rfl, rfl⟩)
    · exact registered_path_survives old
    · exact .single (by decide)

/-! ## Interpretation of the revision cones -/

/-- A local revision can affect a recursively evaluated card only if the card
is inside the certified cone. The rules can inspect any of their actual parents. -/
theorem stable_outside_witness_cone {V : Type*} (before after : ∀ c, revisedClaimDAG.Rule V c)
    (same : ∀ c, c ≠ .C15A → before c = after c) {c : ClaimId} (outside : revisedCone15A c = false) :
    revisedClaimDAG.evaluate before c = revisedClaimDAG.evaluate after c := by
  by_contra changed
  have inside := (revised_cone15A_exact c).2 (revisedClaimDAG.blastRadius_sound before after
    .C15A same c changed)
  simp [outside] at inside

/-- The cone bound is sharp for local rules. Start with a silent network and
change just the root to raise a flag. Every other card relays any incoming flag. -/
theorem one_revision_realizes_exact_cone (s : ClaimId) :
    ∃ before after : ∀ c, revisedClaimDAG.Rule Bool c,
      (∀ c, c ≠ s → before c = after c) ∧
      ∀ t, revisedClaimDAG.evaluate before t ≠ revisedClaimDAG.evaluate after t ↔
        revisedClaimDAG.Reach s t := by
  let before : ∀ c, revisedClaimDAG.Rule Bool c := fun _ input => decide (∃ p, input p = true)
  let after : ∀ c, revisedClaimDAG.Rule Bool c := fun c input =>
    decide (c = s ∨ ∃ p, input p = true)
  have silent (t : ClaimId) : revisedClaimDAG.evaluate before t = false := by
    induction t using revisedClaimDAG.wellFounded.induction with
    | h t ih =>
      rw [RankedDAG.evaluate]
      change decide (∃ p : {p // revisedClaimDAG.edges p t},
        revisedClaimDAG.evaluate before p.val = true) = false
      apply decide_eq_false_iff_not.mpr
      rintro ⟨p, flag⟩
      simp [ih p.val p.property] at flag
  refine ⟨before, after, ?_, ?_⟩
  · intro c other
    funext input
    simp [before, after, other]
  · intro t
    rw [silent]
    change false ≠ revisedClaimDAG.inConeB s t ↔ _
    refine Iff.trans ?_ (revisedClaimDAG.inConeB_eq_true s t)
    cases revisedClaimDAG.inConeB s t <;> decide

open CategoryTheory

/-- A chronological comparison without a corresponding dependency. The two
cards are ordered by the clock functor, but revising 56A cannot reach card 10. -/
theorem clock_arrow_without_review_arrow :
    let H := revisedClaimDAG.toCausalHistory
    let s : H.Occurrence := ⟨.C56A⟩
    let t : H.Occurrence := ⟨.C10⟩
    Nonempty (H.clockFunctor.obj s ⟶ H.clockFunctor.obj t) ∧ ¬ Nonempty (s ⟶ t) := by
  refine ⟨⟨homOfLE (by decide : revisedTopoRank .C56A ≤ revisedTopoRank .C10)⟩, ?_⟩
  rintro ⟨f⟩
  have path : revisedClaimDAG.Reach .C56A .C10 := leOfHom f
  exact Bool.noConfusion ((revised_cone56A_exact .C10).2 path)

open MeasureTheory

/-- Counting agrees with any exact finite list of gains whose carrier is measurable. -/
theorem count_newly_reached_of_measurable {V : Type*} [MeasurableSpace V]
    (before after : RankedDAG V) (s : V) (gains : Finset V)
    (entries : ∀ t, t ∈ gains ↔ after.Reach s t ∧ ¬ before.Reach s t)
    (hm : MeasurableSet {t | after.Reach s t ∧ ¬ before.Reach s t}) :
    Measure.count {t | after.Reach s t ∧ ¬ before.Reach s t} = (gains.card : ENNReal) := by
  have carrier : {t | after.Reach s t ∧ ¬ before.Reach s t} = (gains : Set V) := by
    ext t
    exact (entries t).symm
  rw [carrier] at hm ⊢
  exact Measure.count_apply_finset' hm

local instance : MeasurableSpace ClaimId := ⊤

/-- With the discrete measurable structure, every gained set is measurable. -/
theorem count_newly_reached (s : ClaimId) :
    Measure.count {t | revisedClaimDAG.Reach s t ∧ ¬ baselineDAG.Reach s t} =
      ((gainedTargets s).toFinset.card : ENNReal) :=
  count_newly_reached_of_measurable baselineDAG revisedClaimDAG s _
    (fun t => List.mem_toFinset.trans (gained_targets_exact s t)) (Set.toFinite _).measurableSet

/-- An explicit linear response model. Each target receives one copy of a
source amplitude whenever there is a route, regardless of the number of routes. -/
noncomputable def reachMatrix (G : RankedDAG ClaimId) (K : Type*) [Zero K] [One K] :
    Matrix ClaimId ClaimId K := by
  classical
  exact fun t s => if G.Reach s t then 1 else 0

noncomputable def impulse {K : Type*} [Semiring K] (G : RankedDAG ClaimId) (s t : ClaimId)
    (z : K) : K := (reachMatrix G K).mulVec (Pi.single s z) t

/-- Subtracting the two impulse responses isolates exactly the gained cells. -/
theorem impulse_difference {K : Type*} [Ring K] (s t : ClaimId) (z : K) :
    impulse revisedClaimDAG s t z - impulse baselineDAG s t z =
      if t ∈ gainedTargets s then z else 0 := by
  classical
  have entry (G : RankedDAG ClaimId) :
      impulse G s t z = (if G.Reach s t then (1 : K) else 0) * z :=
    dotProduct_single (reachMatrix G K t) z s
  rw [entry, entry]
  by_cases old : baselineDAG.Reach s t
  · simp [old, historical_reach_survives old, gained_targets_exact]
  · by_cases newPath : revisedClaimDAG.Reach s t <;> simp [old, newPath, gained_targets_exact]

/-- The derivative of the change in a real impulse response is exactly the
indicator of a gained destination, at every amplitude. -/
theorem real_revision_derivative (s t : ClaimId) (z : ℝ) :
    HasDerivAt (fun x : ℝ => impulse revisedClaimDAG s t x - impulse baselineDAG s t x)
      (if t ∈ gainedTargets s then 1 else 0) z := by
  simp only [impulse_difference]
  by_cases hit : t ∈ gainedTargets s
  · simp only [ite_eq_left hit]
    exact hasDerivAt_id' z
  · simp only [ite_eq_right hit]
    exact hasDerivAt_const z (0 : ℝ)

open Filter Topology

/-- In the complex model, convergence of the input signal yields its limit
at a gained target and a zero difference at every other target. -/
theorem complex_revision_limit {ι : Type*} {l : Filter ι} {signal : ι → ℂ} {z : ℂ}
    (input : Tendsto signal l (𝓝 z)) (s t : ClaimId) :
    Tendsto (fun i => impulse revisedClaimDAG s t (signal i) - impulse baselineDAG s t (signal i))
      l (𝓝 (if t ∈ gainedTargets s then z else 0)) := by
  by_cases hit : t ∈ gainedTargets s
  · simpa only [impulse_difference, ite_eq_left hit] using input
  · simp only [impulse_difference, ite_eq_right hit]
    exact tendsto_const_nhds

/-- A nonzero impulse detects precisely the gained destinations. -/
theorem impulse_changed_iff {K : Type*} [Ring K] (s t : ClaimId) (z : K) :
    impulse revisedClaimDAG s t z ≠ impulse baselineDAG s t z ↔ t ∈ gainedTargets s ∧ z ≠ 0 := by
  rw [← sub_ne_zero, impulse_difference]
  by_cases hit : t ∈ gainedTargets s <;> simp [hit]

/-- The 15A response gains the input at 44 and agrees at 52. Both
destinations are in the revised cone, so this distinguishes reach from gain. -/
theorem witness_impulses (z : ℂ) :
    impulse revisedClaimDAG .C15A .C44 z - impulse baselineDAG .C15A .C44 z = z ∧
    impulse revisedClaimDAG .C15A .C52 z = impulse baselineDAG .C15A .C52 z := by
  refine ⟨?_, sub_eq_zero.mp ?_⟩
  · rw [impulse_difference, ite_eq_left (by decide)]
  · rw [impulse_difference, ite_eq_right (by decide)]

/- Check the transitive proof dependencies of every theorem declared in this file. -/
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in (← Lean.getEnv).constants.map₂ do
    if info.isTheorem then
      for foundation in ← Lean.collectAxioms name do
        unless allowed.contains foundation do
          throwError "{name} depends on unexpected foundation {foundation}"

end DDF.FormalTests.ClaimGraphRevisedGovernanceModel
