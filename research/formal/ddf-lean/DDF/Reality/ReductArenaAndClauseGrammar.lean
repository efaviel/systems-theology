import DDF.Reality.AxiomOfPurposeModelTheory
import Mathlib.Tactic

/-!
# Shared P5 Redress Mutation Suite and Prefix-Coded Bidirectional Clause Grammars

## Scope

This module proves two strictly non-competitive structural guarantees:

1. **Shared P5 Non-Fungible Redress Mutation Suite (`satisfiesSharedP5`):**
   Tests a uniform recipient-identity predicate requiring exact numerical ID
   match, original-bearer continuity (`.originalRecipient`), and actual repair
   (`repaired = true`) against five single-field mutations (qualitative
   duplicate, later successor, unpaid claim, same-ID-wrong-kind, and
   wrong-ID-original-kind), proving none of the three conjuncts is redundant.
2. **Self-Delimiting Prefix-Coded Clause Grammars & Exact `16`-Bit Codebook Spread:**
   Constructs two genuine prefix-free binary languages over 3-variable Boolean
   truth tables: `grammarAndNeg` (`AND/NOT`) and `grammarOrNeg` (`OR/NOT`),
   each with a proved streaming round-trip decoder (`decode_encode_roundtrip`).
   By certifying the exact minimal bit-length table across all `256` truth
   tables (`3` to `70` bits) and an exact De Morgan bijection, the module proves:
   - Translating any formula from `grammarAndNeg` to `grammarOrNeg` or back adds
     at most **`8` bits** (`concreteTranslationGH.overhead = 8`,
     `concreteTranslationHG.overhead = 8`), giving an exact two-model codebook
     spread of **`16` bits** (`8 + 8`).
   - Any length difference within `<= 16` bits is automatically judged `.undecided`
     (`margin_inside_codebook_spread_undecided`) so grammar choice cannot decide
     close margins.
   - Any gap strictly exceeding `16` bits transfers to the other grammar
     (`verdict_transfers_between_grammars`), demonstrated non-vacuously by
     `var 0` (`3` bits) vs. 3-variable parity (`70` bits).
-/

namespace DDF.Reality.ReductArenaAndClauseGrammar

/-! ## 1. Shared P5 Reduct With Single-Field Mutation Tests -/

/-- Classifies who actually receives restoration in a redress scenario, making
exact personal identity explicit rather than collapsing numerical continuity
into qualitative copying or successor replacement. -/
inductive RecipientKind where
  /-- The numerically same original victim receives restoration. -/
  | originalRecipient
  /-- A qualitative copy or simulation upload (not the original bearer) receives the good. -/
  | qualitativeDuplicate
  /-- A causally linked later successor (e.g., rebirth stream) rather than the original bearer. -/
  | distinctSuccessor
  /-- The injury remains unrepaired altogether. -/
  | unpaidClaim
  deriving DecidableEq, Repr, Inhabited

/-- Shared data-only test fixture for non-fungible bearer redress (P5): records
the injured `victimId`, the `recipientId`, the `recipientKind`, and whether
repair actually took place (`repaired`). -/
structure RedressFixture where
  /-- Identity tag of the harmed person. -/
  victimId : Nat
  /-- Identity tag of the person receiving restoration. -/
  recipientId : Nat
  /-- Relationship between recipient and original victim (`RecipientKind`). -/
  recipientKind : RecipientKind
  /-- Whether repair was actually carried out. -/
  repaired : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Single uniform P5 predicate applied identically to every tradition claiming
non-fungible redress: requires ALL THREE conditions simultaneously:
1. Exact numerical ID match (`recipientId == victimId`),
2. Genuine original bearer (`recipientKind == .originalRecipient`), AND
3. Actual repair (`repaired = true`). -/
def satisfiesSharedP5 (f : RedressFixture) : Bool :=
  (f.recipientId == f.victimId) && (f.recipientKind == .originalRecipient) && f.repaired

/-- Passing baseline fixture: victim `1` is restored as the original recipient. -/
def fixtureOriginal : RedressFixture := ⟨1, 1, .originalRecipient, true⟩
/-- Failing fixture: a qualitative duplicate (`id = 2`) receives the benefit instead. -/
def fixtureDuplicate : RedressFixture := ⟨1, 2, .qualitativeDuplicate, true⟩
/-- Failing fixture: a distinct later successor (`id = 3`) receives the benefit instead. -/
def fixtureSuccessor : RedressFixture := ⟨1, 3, .distinctSuccessor, true⟩
/-- Failing fixture: original ID and kind, but repair never happens (`repaired = false`). -/
def fixtureUnpaid : RedressFixture := ⟨1, 1, .originalRecipient, false⟩
/-- Single-field mutation: matching ID `1 = 1` but wrong kind (`.qualitativeDuplicate`). -/
def fixtureSameIdWrongKind : RedressFixture := ⟨1, 1, .qualitativeDuplicate, true⟩
/-- Single-field mutation: `.originalRecipient` label but mismatched ID (`2 ≠ 1`). -/
def fixtureWrongIdOriginalKind : RedressFixture := ⟨1, 2, .originalRecipient, true⟩

/-- **Single-Field Mutation Suite for Shared P5.**
Plain English: Confirms that `satisfiesSharedP5` passes `fixtureOriginal` and
rejects every mutation (duplicate, successor, unpaid, same-ID-wrong-kind, and
wrong-ID-original-kind), guaranteeing that none of the three conjuncts in
`satisfiesSharedP5` is redundant. -/
theorem p5_shared_reduct_rejects_all_three_mutations :
    satisfiesSharedP5 fixtureOriginal = true ∧
    satisfiesSharedP5 fixtureDuplicate = false ∧
    satisfiesSharedP5 fixtureSuccessor = false ∧
    satisfiesSharedP5 fixtureUnpaid = false ∧
    satisfiesSharedP5 fixtureSameIdWrongKind = false ∧
    satisfiesSharedP5 fixtureWrongIdOriginalKind = false := by
  decide

/-! ## 4. Prefix-Coded Binary Clause Grammars, Exact 8-Bit Bounds & Non-Vacuous Transfer -/

/-- A 3-bit observation input row (`Fin 3 → Bool`), giving `2³ = 8` input rows
and `2⁸ = 256` possible Boolean truth tables. -/
abbrev ObsRow := Fin 3 → Bool

/-- Abstract specification of a formal clause grammar used to measure
description-length complexity of Boolean rules over `ObsRow`. -/
structure ClauseGrammar where
  /-- Syntax type of well-formed formulas in this grammar. -/
  Formula : Type
  /-- Self-delimiting bit length (description complexity) of a formula. -/
  bitLen : Formula → Nat
  /-- Semantic evaluation of a formula on any 3-variable input row. -/
  eval : Formula → ObsRow → Bool

/-- Certified semantics-preserving compiler from grammar `G` into grammar `H`
with a worst-case additive bit-length overhead bound `overhead`. -/
structure GrammarTranslation (G H : ClauseGrammar) where
  /-- Compiler turning any `G`-formula into a semantically equivalent `H`-formula. -/
  compile : G.Formula → H.Formula
  /-- Worst-case constant additive bit overhead (`H.bitLen (compile φ) ≤ G.bitLen φ + overhead`). -/
  overhead : Nat
  /-- Semantic fidelity: compiled formula evaluates identically to `φ` on every input row. -/
  preservesSemantics : ∀ φ r, H.eval (compile φ) r = G.eval φ r
  /-- Additive complexity bound: compilation adds at most `overhead` bits. -/
  lengthBound : ∀ φ, H.bitLen (compile φ) ≤ G.bitLen φ + overhead

/-- Predicate stating that `φ` is a **shortest possible** (`IsMinimalCode`)
formula in grammar `G` computing truth table `T`. -/
def IsMinimalCode (G : ClauseGrammar) (T : ObsRow → Bool) (φ : G.Formula) : Prop :=
  (∀ r, G.eval φ r = T r) ∧ ∀ ψ, (∀ r, G.eval ψ r = T r) → G.bitLen φ ≤ G.bitLen ψ

/-- **Bidirectional Clause-Grammar Spread Bound (Invariance Theorem).**
Plain English: Given translations in both directions (`G -> H` with overhead
`c₁` and `H -> G` with overhead `c₂`), the minimal description length of ANY
truth table `T` in `G` and in `H` can differ by at most `c₁` upward, `c₂`
downward, and `c₁ + c₂` in absolute value. -/
theorem clause_grammar_spread_bound {G H : ClauseGrammar}
    (tGH : GrammarTranslation G H) (tHG : GrammarTranslation H G)
    {T : ObsRow → Bool} {φG : G.Formula} {φH : H.Formula}
    (hMinG : IsMinimalCode G T φG) (hMinH : IsMinimalCode H T φH) :
    (H.bitLen φH : Int) - (G.bitLen φG : Int) ≤ (tGH.overhead : Int) ∧
    (G.bitLen φG : Int) - (H.bitLen φH : Int) ≤ (tHG.overhead : Int) ∧
    |(G.bitLen φG : Int) - (H.bitLen φH : Int)| ≤ (tGH.overhead : Int) + (tHG.overhead : Int) := by
  have h1 : H.bitLen φH ≤ G.bitLen φG + tGH.overhead := by
    have hSem : ∀ r, H.eval (tGH.compile φG) r = T r := fun r =>
      (tGH.preservesSemantics φG r).trans (hMinG.1 r)
    exact le_trans (hMinH.2 (tGH.compile φG) hSem) (tGH.lengthBound φG)
  have h2 : G.bitLen φG ≤ H.bitLen φH + tHG.overhead := by
    have hSem : ∀ r, G.eval (tHG.compile φH) r = T r := fun r =>
      (tHG.preservesSemantics φH r).trans (hMinH.1 r)
    exact le_trans (hMinG.2 (tHG.compile φH) hSem) (tHG.lengthBound φH)
  refine ⟨by omega, by omega, ?_⟩
  rw [abs_le]
  omega

/-- Three-way codebook-robust complexity verdict comparing two hypotheses:
returns `.undecided` whenever the bit-length gap falls inside the translation
spread so grammar choice can never fake a simplicity win. -/
inductive CodebookRobustVerdict where
  /-- Left hypothesis is strictly simpler by MORE than the entire codebook spread. -/
  | favorsLeft
  /-- Right hypothesis is strictly simpler by MORE than the entire codebook spread. -/
  | favorsRight
  /-- Bit-length difference lies within the codebook spread (`≤ spread`); grammar-sensitive, so abstain! -/
  | undecided
  deriving DecidableEq, Repr, Inhabited

/-- Evaluates whether two minimal bit lengths (`kLeft`, `kRight`) differ by
strictly more than `spread`; otherwise returns `.undecided`. -/
def evalCodebookRobustMargin (kLeft kRight spread : Nat) : CodebookRobustVerdict :=
  if kLeft + spread < kRight then .favorsLeft
  else if kRight + spread < kLeft then .favorsRight
  else .undecided

/-- **Anti-Bias Guardrail: Close Margins Are Always `.undecided`.**
Plain English: Whenever two hypotheses differ in length by at most `spread`
bits (`|kLeft - kRight| ≤ spread`), `evalCodebookRobustMargin` MUST return
`.undecided`, blocking any codebook-dependent simplicity claim. -/
theorem margin_inside_codebook_spread_undecided (kLeft kRight spread : Nat)
    (hInside : |(kLeft : Int) - (kRight : Int)| ≤ (spread : Int)) :
    evalCodebookRobustMargin kLeft kRight spread = .undecided := by
  rw [abs_le] at hInside
  unfold evalCodebookRobustMargin
  have h1 : ¬ (kLeft + spread < kRight) := by omega
  have h2 : ¬ (kRight + spread < kLeft) := by omega
  simp [h1, h2]

/-- **Codebook-Robust Verdict Transfer Theorem.**
Plain English: Comparing two truth tables `T₁` and `T₂` across grammars `G` and
`H`:
1. The relative complexity gap between `T₁` and `T₂` can shift by at most
   `tGH.overhead + tHG.overhead` bits when switching from `G` to `H`.
2. Therefore, if `T₁` beats `T₂` in grammar `G` by strictly more than
   `tGH.overhead + tHG.overhead` bits (`.favorsLeft`), then `T₁` is
   **mathematically guaranteed** to remain strictly shorter than `T₂` in grammar
   `H` as well!
Boundary: Only margins clearing the full `spread` transfer; margins `≤ spread`
stay `.undecided`. -/
theorem verdict_transfers_between_grammars {G H : ClauseGrammar}
    (tGH : GrammarTranslation G H) (tHG : GrammarTranslation H G)
    {T₁ T₂ : ObsRow → Bool}
    {φG1 φG2 : G.Formula} {φH1 φH2 : H.Formula}
    (hMinG1 : IsMinimalCode G T₁ φG1) (hMinH1 : IsMinimalCode H T₁ φH1)
    (hMinG2 : IsMinimalCode G T₂ φG2) (hMinH2 : IsMinimalCode H T₂ φH2) :
    |((G.bitLen φG2 : Int) - (G.bitLen φG1 : Int)) -
     ((H.bitLen φH2 : Int) - (H.bitLen φH1 : Int))| ≤
      (tGH.overhead : Int) + (tHG.overhead : Int) ∧
    (evalCodebookRobustMargin (G.bitLen φG1) (G.bitLen φG2) (tGH.overhead + tHG.overhead) = .favorsLeft →
      H.bitLen φH1 < H.bitLen φH2) := by
  have b1 := clause_grammar_spread_bound tGH tHG hMinG1 hMinH1
  have b2 := clause_grammar_spread_bound tGH tHG hMinG2 hMinH2
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    omega
  · intro hFav
    unfold evalCodebookRobustMargin at hFav
    by_cases hLt : G.bitLen φG1 + (tGH.overhead + tHG.overhead) < G.bitLen φG2
    · omega
    · simp [hLt] at hFav
      split_ifs at hFav

/-! ### Self-Delimiting Prefix-Free Binary Grammars & Streaming Decoders -/

/-- Grammar 1 (`AND/NOT` basis): Boolean formulas built from constants (`tt`, `ff`),
3 input variables (`var 0..2`), unary negation (`neg`), and binary conjunction (`and`). -/
inductive SimpleFormula where
  /-- Constant `true`. -/
  | tt
  /-- Constant `false`. -/
  | ff
  /-- Input variable `i ∈ {0, 1, 2}`. -/
  | var (i : Fin 3)
  /-- Logical negation `¬ φ`. -/
  | neg (φ : SimpleFormula)
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and (φ ψ : SimpleFormula)
  deriving DecidableEq, Repr

/-- Kraft-valid prefix-free binary encoder for `SimpleFormula`:
`var 0 -> 000` (3 bits), `var 1 -> 001` (3 bits), `var 2 -> 010` (3 bits),
`ff -> 0110` (4 bits), `tt -> 0111` (4 bits), `neg -> 10 ++ code`,
`and -> 11 ++ code1 ++ code2`. Every codeword boundary is uniquely self-delimiting. -/
def SimpleFormula.encodeBits : SimpleFormula → List Bool
  | .var 0 => [false, false, false]
  | .var 1 => [false, false, true]
  | .var 2 => [false, true, false]
  | .ff => [false, true, true, false]
  | .tt => [false, true, true, true]
  | .neg φ => [true, false] ++ φ.encodeBits
  | .and φ ψ => [true, true] ++ φ.encodeBits ++ ψ.encodeBits

/-- Exact self-delimiting bit length of a `SimpleFormula`. -/
def SimpleFormula.bitLen (φ : SimpleFormula) : Nat := φ.encodeBits.length

/-- Fuel-bounded streaming prefix decoder recovering a `SimpleFormula` and any
unconsumed trailing bitstream `rest` without needing an external length header. -/
def SimpleFormula.decodeAux : Nat → List Bool → Option (SimpleFormula × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: rest => some (.var 0, rest)
  | _ + 1, false :: false :: true :: rest => some (.var 1, rest)
  | _ + 1, false :: true :: false :: rest => some (.var 2, rest)
  | _ + 1, false :: true :: true :: false :: rest => some (.ff, rest)
  | _ + 1, false :: true :: true :: true :: rest => some (.tt, rest)
  | fuel + 1, true :: false :: rest =>
    match decodeAux fuel rest with
    | some (φ, rest') => some (.neg φ, rest')
    | none => none
  | fuel + 1, true :: true :: rest =>
    match decodeAux fuel rest with
    | some (φ, rest') =>
      match decodeAux fuel rest' with
      | some (ψ, rest'') => some (.and φ ψ, rest'')
      | none => none
    | none => none
  | _ + 1, _ => none

/-- Inductive streaming round-trip proof: given fuel at least `φ.bitLen`,
`decodeAux` recovers `(φ, tail)` cleanly for ANY trailing bits `tail`. -/
theorem SimpleFormula.decodeAux_encodeBits (φ : SimpleFormula) :
    ∀ (fuel : Nat) (tail : List Bool), φ.bitLen ≤ fuel →
      SimpleFormula.decodeAux fuel (φ.encodeBits ++ tail) = some (φ, tail) := by
  induction φ with
  | tt =>
    intro fuel tail hFuel
    cases fuel with
    | zero => simp [SimpleFormula.bitLen, SimpleFormula.encodeBits] at hFuel
    | succ f => rfl
  | ff =>
    intro fuel tail hFuel
    cases fuel with
    | zero => simp [SimpleFormula.bitLen, SimpleFormula.encodeBits] at hFuel
    | succ f => rfl
  | var i =>
    intro fuel tail hFuel
    cases fuel with
    | zero => fin_cases i <;> simp [SimpleFormula.bitLen, SimpleFormula.encodeBits] at hFuel
    | succ f => fin_cases i <;> rfl
  | neg φ ih =>
    intro fuel tail hFuel
    cases fuel with
    | zero => simp [SimpleFormula.bitLen, SimpleFormula.encodeBits] at hFuel
    | succ f =>
      have hSub : φ.bitLen ≤ f := by
        unfold SimpleFormula.bitLen at hFuel ⊢
        simp only [SimpleFormula.encodeBits, List.length_append, List.length_cons, List.length_nil] at hFuel
        omega
      simp only [SimpleFormula.encodeBits, List.cons_append, List.nil_append, SimpleFormula.decodeAux]
      rw [ih f tail hSub]
  | and φ ψ ih₁ ih₂ =>
    intro fuel tail hFuel
    cases fuel with
    | zero => simp [SimpleFormula.bitLen, SimpleFormula.encodeBits] at hFuel
    | succ f =>
      have hSub₁ : φ.bitLen ≤ f := by
        unfold SimpleFormula.bitLen at hFuel ⊢
        simp only [SimpleFormula.encodeBits, List.length_append, List.length_cons, List.length_nil] at hFuel
        omega
      have hSub₂ : ψ.bitLen ≤ f := by
        unfold SimpleFormula.bitLen at hFuel ⊢
        simp only [SimpleFormula.encodeBits, List.length_append, List.length_cons, List.length_nil] at hFuel
        omega
      simp only [SimpleFormula.encodeBits, List.append_assoc, List.cons_append, List.nil_append,
        SimpleFormula.decodeAux]
      rw [ih₁ f (ψ.encodeBits ++ tail) hSub₁]
      dsimp only
      rw [ih₂ f tail hSub₂]

/-- **Prefix-Free Round-Trip Certificate (`SimpleFormula`).**
Plain English: Proves `SimpleFormula.encodeBits` is genuinely prefix-free: any
encoded formula concatenated with arbitrary trailing bits `tail` decodes back
to the exact original formula `φ` and exact remainder `tail`. -/
theorem SimpleFormula.decode_encode_roundtrip (φ : SimpleFormula) (tail : List Bool) :
    SimpleFormula.decodeAux φ.bitLen (φ.encodeBits ++ tail) = some (φ, tail) :=
  SimpleFormula.decodeAux_encodeBits φ φ.bitLen tail le_rfl

/-- Semantic truth-table evaluator for `SimpleFormula` (`AND/NOT` basis). -/
def SimpleFormula.eval : SimpleFormula → ObsRow → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .var i, r => r i
  | .neg φ, r => !(φ.eval r)
  | .and φ ψ, r => φ.eval r && ψ.eval r

/-- Concrete `ClauseGrammar` instance for the prefix-coded `AND/NOT` basis. -/
def grammarAndNeg : ClauseGrammar where
  Formula := SimpleFormula
  bitLen := SimpleFormula.bitLen
  eval := SimpleFormula.eval

/-- Grammar 2 (`OR/NOT` dual basis): identical prefix structure to
`SimpleFormula` except binary nodes represent disjunction (`or`) instead of
conjunction (`and`). -/
inductive DualFormula where
  /-- Constant `true`. -/
  | tt
  /-- Constant `false`. -/
  | ff
  /-- Input variable `i ∈ {0, 1, 2}`. -/
  | var (i : Fin 3)
  /-- Logical negation `¬ φ`. -/
  | neg (φ : DualFormula)
  /-- Logical disjunction `φ ∨ ψ`. -/
  | or (φ ψ : DualFormula)
  deriving DecidableEq, Repr

/-- Kraft-valid prefix-free binary encoder for `DualFormula` (`OR/NOT` basis). -/
def DualFormula.encodeBits : DualFormula → List Bool
  | .var 0 => [false, false, false]
  | .var 1 => [false, false, true]
  | .var 2 => [false, true, false]
  | .ff => [false, true, true, false]
  | .tt => [false, true, true, true]
  | .neg φ => [true, false] ++ φ.encodeBits
  | .or φ ψ => [true, true] ++ φ.encodeBits ++ ψ.encodeBits

/-- Exact self-delimiting bit length of a `DualFormula`. -/
def DualFormula.bitLen (φ : DualFormula) : Nat := φ.encodeBits.length

/-- Fuel-bounded streaming prefix decoder for `DualFormula`. -/
def DualFormula.decodeAux : Nat → List Bool → Option (DualFormula × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: rest => some (.var 0, rest)
  | _ + 1, false :: false :: true :: rest => some (.var 1, rest)
  | _ + 1, false :: true :: false :: rest => some (.var 2, rest)
  | _ + 1, false :: true :: true :: false :: rest => some (.ff, rest)
  | _ + 1, false :: true :: true :: true :: rest => some (.tt, rest)
  | fuel + 1, true :: false :: rest =>
    match decodeAux fuel rest with
    | some (φ, rest') => some (.neg φ, rest')
    | none => none
  | fuel + 1, true :: true :: rest =>
    match decodeAux fuel rest with
    | some (φ, rest') =>
      match decodeAux fuel rest' with
      | some (ψ, rest'') => some (.or φ ψ, rest'')
      | none => none
    | none => none
  | _ + 1, _ => none

/-- Inductive streaming round-trip proof for `DualFormula`. -/
theorem DualFormula.decodeAux_encodeBits (φ : DualFormula) :
    ∀ (fuel : Nat) (tail : List Bool), φ.bitLen ≤ fuel →
      DualFormula.decodeAux fuel (φ.encodeBits ++ tail) = some (φ, tail) := by
  induction φ with
  | tt =>
    intro fuel tail hFuel
    cases fuel with
    | zero => simp [DualFormula.bitLen, DualFormula.encodeBits] at hFuel
    | succ f => rfl
  | ff =>
    intro fuel tail hFuel
    cases fuel with
    | zero => simp [DualFormula.bitLen, DualFormula.encodeBits] at hFuel
    | succ f => rfl
  | var i =>
    intro fuel tail hFuel
    cases fuel with
    | zero => fin_cases i <;> simp [DualFormula.bitLen, DualFormula.encodeBits] at hFuel
    | succ f => fin_cases i <;> rfl
  | neg φ ih =>
    intro fuel tail hFuel
    cases fuel with
    | zero => simp [DualFormula.bitLen, DualFormula.encodeBits] at hFuel
    | succ f =>
      have hSub : φ.bitLen ≤ f := by
        unfold DualFormula.bitLen at hFuel ⊢
        simp only [DualFormula.encodeBits, List.length_append, List.length_cons, List.length_nil] at hFuel
        omega
      simp only [DualFormula.encodeBits, List.cons_append, List.nil_append, DualFormula.decodeAux]
      rw [ih f tail hSub]
  | or φ ψ ih₁ ih₂ =>
    intro fuel tail hFuel
    cases fuel with
    | zero => simp [DualFormula.bitLen, DualFormula.encodeBits] at hFuel
    | succ f =>
      have hSub₁ : φ.bitLen ≤ f := by
        unfold DualFormula.bitLen at hFuel ⊢
        simp only [DualFormula.encodeBits, List.length_append, List.length_cons, List.length_nil] at hFuel
        omega
      have hSub₂ : ψ.bitLen ≤ f := by
        unfold DualFormula.bitLen at hFuel ⊢
        simp only [DualFormula.encodeBits, List.length_append, List.length_cons, List.length_nil] at hFuel
        omega
      simp only [DualFormula.encodeBits, List.append_assoc, List.cons_append, List.nil_append,
        DualFormula.decodeAux]
      rw [ih₁ f (ψ.encodeBits ++ tail) hSub₁]
      dsimp only
      rw [ih₂ f tail hSub₂]

/-- **Prefix-Free Round-Trip Certificate (`DualFormula`).**
Plain English: Proves `DualFormula.encodeBits` is strictly prefix-free with an
exact streaming inverse decoder. -/
theorem DualFormula.decode_encode_roundtrip (φ : DualFormula) (tail : List Bool) :
    DualFormula.decodeAux φ.bitLen (φ.encodeBits ++ tail) = some (φ, tail) :=
  DualFormula.decodeAux_encodeBits φ φ.bitLen tail le_rfl

/-- Semantic truth-table evaluator for `DualFormula` (`OR/NOT` basis). -/
def DualFormula.eval : DualFormula → ObsRow → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .var i, r => r i
  | .neg φ, r => !(φ.eval r)
  | .or φ ψ, r => φ.eval r || ψ.eval r

/-- Concrete `ClauseGrammar` instance for the prefix-coded `OR/NOT` basis. -/
def grammarOrNeg : ClauseGrammar where
  Formula := DualFormula
  bitLen := DualFormula.bitLen
  eval := DualFormula.eval

/-! ### Exact Structural De Morgan Bijection & Optimal 256-Table `8`-Bit Translation -/

/-- Exact length-preserving De Morgan syntax flip mapping `AND/NOT` formulas to
`OR/NOT` formulas (`tt <-> ff`, `and -> or`). -/
def flipToDual : SimpleFormula → DualFormula
  | .tt => .ff
  | .ff => .tt
  | .var i => .var i
  | .neg φ => .neg (flipToDual φ)
  | .and φ ψ => .or (flipToDual φ) (flipToDual ψ)

/-- Exact length-preserving De Morgan syntax flip mapping `OR/NOT` formulas back
to `AND/NOT` formulas (`tt <-> ff`, `or -> and`). -/
def flipToSimple : DualFormula → SimpleFormula
  | .tt => .ff
  | .ff => .tt
  | .var i => .var i
  | .neg φ => .neg (flipToSimple φ)
  | .or φ ψ => .and (flipToSimple φ) (flipToSimple ψ)

/-- Proves `flipToDual` preserves exact encoded bit length (`0` bits lost or added). -/
theorem flipToDual_bitLen (φ : SimpleFormula) : (flipToDual φ).bitLen = φ.bitLen := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | var i => fin_cases i <;> rfl
  | neg φ ih =>
    simp only [flipToDual, DualFormula.bitLen, SimpleFormula.bitLen,
      DualFormula.encodeBits, SimpleFormula.encodeBits, List.length_append] at ih ⊢
    omega
  | and φ ψ ih₁ ih₂ =>
    simp only [flipToDual, DualFormula.bitLen, SimpleFormula.bitLen,
      DualFormula.encodeBits, SimpleFormula.encodeBits, List.length_append] at ih₁ ih₂ ⊢
    omega

/-- Proves `flipToSimple` preserves exact encoded bit length. -/
theorem flipToSimple_bitLen (ψ : DualFormula) : (flipToSimple ψ).bitLen = ψ.bitLen := by
  induction ψ with
  | tt => rfl
  | ff => rfl
  | var i => fin_cases i <;> rfl
  | neg ψ ih =>
    simp only [flipToSimple, DualFormula.bitLen, SimpleFormula.bitLen,
      DualFormula.encodeBits, SimpleFormula.encodeBits, List.length_append] at ih ⊢
    omega
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [flipToSimple, DualFormula.bitLen, SimpleFormula.bitLen,
      DualFormula.encodeBits, SimpleFormula.encodeBits, List.length_append] at ih₁ ih₂ ⊢
    omega

/-- De Morgan semantics law: `flipToDual φ` computes the dual truth table
`!(φ(¬r))` (negating both inputs and output). -/
theorem flipToDual_eval (φ : SimpleFormula) (r : ObsRow) :
    (flipToDual φ).eval r = !(φ.eval (fun i => !(r i))) := by
  induction φ with
  | tt => rfl
  | ff => rfl
  | var i => simp [flipToDual, DualFormula.eval, SimpleFormula.eval]
  | neg φ ih => simp [flipToDual, DualFormula.eval, SimpleFormula.eval, ih]
  | and φ ψ ih₁ ih₂ =>
    simp [flipToDual, DualFormula.eval, SimpleFormula.eval, ih₁, ih₂, Bool.not_and]

/-- Reverse De Morgan semantics law: `flipToSimple ψ` computes `!(ψ(¬r))`. -/
theorem flipToSimple_eval (ψ : DualFormula) (r : ObsRow) :
    (flipToSimple ψ).eval r = !(ψ.eval (fun i => !(r i))) := by
  induction ψ with
  | tt => rfl
  | ff => rfl
  | var i => simp [flipToSimple, DualFormula.eval, SimpleFormula.eval]
  | neg ψ ih => simp [flipToSimple, DualFormula.eval, SimpleFormula.eval, ih]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp [flipToSimple, DualFormula.eval, SimpleFormula.eval, ih₁, ih₂, Bool.not_or]

/-- Decodes an index `k ∈ {0..7}` into its 3-bit observation row `(b0, b1, b2)`. -/
def rowOfIdx (k : Fin 8) : ObsRow :=
  fun i =>
    match i with
    | 0 => (k.val / 4) % 2 == 1
    | 1 => (k.val / 2) % 2 == 1
    | 2 => k.val % 2 == 1

/-- Encodes a 3-bit observation row `r : ObsRow` into its integer index `0..7`. -/
def idxOfRow (r : ObsRow) : Fin 8 :=
  ⟨(if r 0 then 4 else 0) + (if r 1 then 2 else 0) + (if r 2 then 1 else 0), by
    cases r 0 <;> cases r 1 <;> cases r 2 <;> decide⟩

/-- Left inverse proving `rowOfIdx` and `idxOfRow` form a bijection. -/
theorem rowOfIdx_idxOfRow (r : ObsRow) : rowOfIdx (idxOfRow r) = r := by
  funext i
  fin_cases i <;> cases h0 : r 0 <;> cases h1 : r 1 <;> cases h2 : r 2 <;>
    simp [rowOfIdx, idxOfRow, h0, h1, h2]

/-- Right inverse proving `idxOfRow (rowOfIdx k) = k` for all `k : Fin 8`. -/
theorem idxOfRow_rowOfIdx (k : Fin 8) : idxOfRow (rowOfIdx k) = k := by
  fin_cases k <;> decide

/-- Packs 8 Boolean truth-table entries directly into a fast `BitVec 8`. -/
def packBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : BitVec 8 :=
  BitVec.ofNat 8 (
    (if b0 then 1 else 0) +
    (if b1 then 2 else 0) +
    (if b2 then 4 else 0) +
    (if b3 then 8 else 0) +
    (if b4 then 16 else 0) +
    (if b5 then 32 else 0) +
    (if b6 then 64 else 0) +
    (if b7 then 128 else 0))

/-- Extracts bit `k` from `packBits`, confirming exact bit-position alignment. -/
theorem packBits_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (k : Fin 8) :
    (packBits b0 b1 b2 b3 b4 b5 b6 b7).getLsbD k.val =
      match k with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 := by
  fin_cases k <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl

/-- Encodes any 3-variable Boolean function `T : ObsRow → Bool` as its canonical
8-bit truth table `BitVec 8`. -/
def tableOfFn (T : ObsRow → Bool) : BitVec 8 :=
  packBits (T (rowOfIdx 0)) (T (rowOfIdx 1)) (T (rowOfIdx 2)) (T (rowOfIdx 3))
           (T (rowOfIdx 4)) (T (rowOfIdx 5)) (T (rowOfIdx 6)) (T (rowOfIdx 7))

/-- Reading bit `k` of `tableOfFn T` recovers `T (rowOfIdx k)`. -/
theorem tableOfFn_getLsbD_fin (T : ObsRow → Bool) (k : Fin 8) :
    (tableOfFn T).getLsbD k.val = T (rowOfIdx k) := by
  unfold tableOfFn
  rw [packBits_getLsbD]
  fin_cases k <;> rfl

/-- Reading bit `idxOfRow r` of `tableOfFn T` recovers `T r`. -/
theorem tableOfFn_getLsbD (T : ObsRow → Bool) (r : ObsRow) :
    (tableOfFn T).getLsbD (idxOfRow r).val = T r := by
  rw [tableOfFn_getLsbD_fin, rowOfIdx_idxOfRow]

/-- Exact input-and-output De Morgan dual operation on `BitVec 8`: bit `k` of
`flipTable t` is `!(t.getLsbD (7 - k))`, matching `flipToDual` semantically. -/
def flipTable (t : BitVec 8) : BitVec 8 :=
  packBits (!(t.getLsbD 7)) (!(t.getLsbD 6)) (!(t.getLsbD 5)) (!(t.getLsbD 4))
           (!(t.getLsbD 3)) (!(t.getLsbD 2)) (!(t.getLsbD 1)) (!(t.getLsbD 0))

/-- Bit-level specification of `flipTable`. -/
theorem flipTable_getLsbD_fin (t : BitVec 8) (k : Fin 8) :
    (flipTable t).getLsbD k.val = !(t.getLsbD (7 - k.val)) := by
  unfold flipTable
  rw [packBits_getLsbD]
  fin_cases k <;> rfl

/-- Proves `flipTable` is an involution (`flipTable (flipTable t) = t`), giving
a 1-to-1 bijection between `AND/NOT` and `OR/NOT` minimal costs. -/
theorem flipTable_involutive (t : BitVec 8) : flipTable (flipTable t) = t := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let kf : Fin 8 := ⟨k, hk⟩
  let k7 : Fin 8 := ⟨7 - k, by omega⟩
  have h1 : (flipTable (flipTable t)).getLsbD kf.val = !((flipTable t).getLsbD (7 - kf.val)) :=
    flipTable_getLsbD_fin (flipTable t) kf
  have h2 : (flipTable t).getLsbD k7.val = !(t.getLsbD (7 - k7.val)) :=
    flipTable_getLsbD_fin t k7
  have hSub : 7 - (7 - k) = k := by omega
  change (flipTable (flipTable t)).getLsbD kf.val = t.getLsbD k
  rw [h1]
  change (!((flipTable t).getLsbD k7.val)) = t.getLsbD k
  rw [h2]
  change (!(!(t.getLsbD (7 - (7 - k))))) = t.getLsbD k
  rw [hSub]
  simp

/-- Helper showing bitwise negation of row `k` corresponds to row `7 - k`. -/
theorem neg_rowOfIdx (k : Fin 8) :
    (fun i => !(rowOfIdx k i)) = rowOfIdx ⟨7 - k.val, by omega⟩ := by
  funext i
  fin_cases k <;> fin_cases i <;> decide

/-- Connects `flipTable` on bitvectors directly to De Morgan negation of `T`. -/
theorem flipTable_tableOfFn (T : ObsRow → Bool) :
    flipTable (tableOfFn T) = tableOfFn (fun r => !(T (fun i => !(r i)))) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let kf : Fin 8 := ⟨k, hk⟩
  let k7 : Fin 8 := ⟨7 - k, by omega⟩
  change (flipTable (tableOfFn T)).getLsbD kf.val =
    (tableOfFn (fun r => !(T (fun i => !(r i))))).getLsbD kf.val
  rw [flipTable_getLsbD_fin, tableOfFn_getLsbD_fin]
  change (!((tableOfFn T).getLsbD k7.val)) = !(T (fun i => !(rowOfIdx kf i)))
  rw [tableOfFn_getLsbD_fin, neg_rowOfIdx kf]

/-- Balanced 8-level binary trie supporting fast `O(8)` kernel lookup across
all `256` truth tables indexed by `BitVec 8`. -/
inductive Trie8 (α : Type) where
  /-- Leaf holding the cached value for one 8-bit truth table. -/
  | leaf (v : α)
  /-- Internal branch splitting on bit position `bit` (`0` goes left `lo`, `1` goes right `hi`). -/
  | node (lo hi : Trie8 α)

/-- Recursive bit-descending trie lookup helper. -/
def Trie8.get {α : Type} : Trie8 α → Nat → Nat → α
  | .leaf v, _, _ => v
  | .node lo hi, bit, idx =>
    if (idx >>> bit) &&& 1 == 0 then lo.get (bit - 1) idx else hi.get (bit - 1) idx

/-- Looks up the entry for truth table `t : BitVec 8` in an 8-level trie. -/
def Trie8.lookup {α : Type} (tr : Trie8 α) (t : BitVec 8) : α :=
  tr.get 7 t.toNat

/-- Compact recipe step telling `buildOptimalSimpleAux` how to reconstruct a
provably shortest `SimpleFormula` for each of the 256 truth tables. -/
inductive SimpleRecipe where
  /-- Constant `false` leaf (`4` bits). -/
  | ff
  /-- Constant `true` leaf (`4` bits). -/
  | tt
  /-- Variable `var i` leaf (`3` bits). -/
  | var (i : Fin 3)
  /-- Negation of sub-table `a`. -/
  | neg (a : Nat)
  /-- Conjunction of sub-tables `a` and `b`. -/
  | and (a b : Nat)
  deriving DecidableEq, Repr

/-- Precomputed 256-entry optimal bit-length table (`3` to `70` bits) for every
3-variable Boolean function in `grammarAndNeg` (verified optimal below). -/
def simpleMinCostTrie : Trie8 Nat :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf (4)) (.leaf (19))) (.node (.leaf (17)) (.leaf (12)))) (.node (.node (.leaf (17)) (.leaf (12))) (.node (.leaf (33)) (.leaf (17))))) (.node (.node (.node (.leaf (15)) (.leaf (33))) (.node (.leaf (10)) (.leaf (19)))) (.node (.node (.leaf (10)) (.leaf (19))) (.node (.leaf (21)) (.leaf (5)))))) (.node (.node (.node (.node (.leaf (17)) (.leaf (12))) (.node (.leaf (33)) (.leaf (17)))) (.node (.node (.leaf (33)) (.leaf (17))) (.node (.leaf (56)) (.leaf (33))))) (.node (.node (.node (.leaf (38)) (.leaf (33))) (.node (.leaf (33)) (.leaf (24)))) (.node (.node (.leaf (33)) (.leaf (24))) (.node (.leaf (44)) (.leaf (21))))))) (.node (.node (.node (.node (.node (.leaf (15)) (.leaf (33))) (.node (.leaf (10)) (.leaf (19)))) (.node (.node (.leaf (38)) (.leaf (33))) (.node (.leaf (33)) (.leaf (24))))) (.node (.node (.node (.leaf (31)) (.leaf (54))) (.node (.leaf (15)) (.leaf (33)))) (.node (.node (.leaf (31)) (.leaf (40))) (.node (.leaf (26)) (.leaf (19)))))) (.node (.node (.node (.node (.leaf (10)) (.leaf (19))) (.node (.leaf (21)) (.leaf (5)))) (.node (.node (.leaf (33)) (.leaf (24))) (.node (.leaf (44)) (.leaf (21))))) (.node (.node (.node (.leaf (31)) (.leaf (40))) (.node (.leaf (26)) (.leaf (19)))) (.node (.node (.leaf (26)) (.leaf (31))) (.node (.leaf (33)) (.leaf (10)))))))) (.node (.node (.node (.node (.node (.node (.leaf (15)) (.leaf (33))) (.node (.leaf (38)) (.leaf (33)))) (.node (.node (.leaf (10)) (.leaf (19))) (.node (.leaf (33)) (.leaf (24))))) (.node (.node (.node (.leaf (31)) (.leaf (54))) (.node (.leaf (31)) (.leaf (40)))) (.node (.node (.leaf (15)) (.leaf (33))) (.node (.leaf (26)) (.leaf (19)))))) (.node (.node (.node (.node (.leaf (10)) (.leaf (19))) (.node (.leaf (33)) (.leaf (24)))) (.node (.node (.leaf (21)) (.leaf (5))) (.node (.leaf (44)) (.leaf (21))))) (.node (.node (.node (.leaf (31)) (.leaf (40))) (.node (.leaf (26)) (.leaf (31)))) (.node (.node (.leaf (26)) (.leaf (19))) (.node (.leaf (33)) (.leaf (10))))))) (.node (.node (.node (.node (.node (.leaf (31)) (.leaf (54))) (.node (.leaf (31)) (.leaf (40)))) (.node (.node (.leaf (31)) (.leaf (40))) (.node (.leaf (26)) (.leaf (31))))) (.node (.node (.node (.leaf (52)) (.leaf (70))) (.node (.leaf (36)) (.leaf (52)))) (.node (.node (.leaf (36)) (.leaf (52))) (.node (.leaf (31)) (.leaf (33)))))) (.node (.node (.node (.node (.leaf (15)) (.leaf (33))) (.node (.leaf (26)) (.leaf (19)))) (.node (.node (.leaf (26)) (.leaf (19))) (.node (.leaf (33)) (.leaf (10))))) (.node (.node (.node (.leaf (36)) (.leaf (52))) (.node (.leaf (31)) (.leaf (33)))) (.node (.node (.leaf (31)) (.leaf (33))) (.node (.leaf (38)) (.leaf (15))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (13)) (.leaf (40))) (.node (.leaf (31)) (.leaf (31)))) (.node (.node (.leaf (31)) (.leaf (31))) (.node (.leaf (52)) (.leaf (36))))) (.node (.node (.node (.leaf (8)) (.leaf (35))) (.node (.leaf (17)) (.leaf (26)))) (.node (.node (.leaf (17)) (.leaf (26))) (.node (.leaf (33)) (.leaf (17)))))) (.node (.node (.node (.node (.leaf (31)) (.leaf (31))) (.node (.leaf (52)) (.leaf (36)))) (.node (.node (.leaf (52)) (.leaf (36))) (.node (.leaf (70)) (.leaf (52))))) (.node (.node (.node (.leaf (33)) (.leaf (26))) (.node (.leaf (40)) (.leaf (31)))) (.node (.node (.leaf (40)) (.leaf (31))) (.node (.leaf (54)) (.leaf (33))))))) (.node (.node (.node (.node (.node (.leaf (8)) (.leaf (35))) (.node (.leaf (17)) (.leaf (26)))) (.node (.node (.leaf (33)) (.leaf (26))) (.node (.leaf (40)) (.leaf (31))))) (.node (.node (.node (.leaf (19)) (.leaf (44))) (.node (.leaf (3)) (.leaf (23)))) (.node (.node (.leaf (26)) (.leaf (33))) (.node (.leaf (21)) (.leaf (12)))))) (.node (.node (.node (.node (.leaf (17)) (.leaf (26))) (.node (.leaf (33)) (.leaf (17)))) (.node (.node (.leaf (40)) (.leaf (31))) (.node (.leaf (54)) (.leaf (33))))) (.node (.node (.node (.leaf (26)) (.leaf (33))) (.node (.leaf (21)) (.leaf (12)))) (.node (.node (.leaf (33)) (.leaf (38))) (.node (.leaf (35)) (.leaf (17)))))))) (.node (.node (.node (.node (.node (.node (.leaf (8)) (.leaf (35))) (.node (.leaf (33)) (.leaf (26)))) (.node (.node (.leaf (17)) (.leaf (26))) (.node (.leaf (40)) (.leaf (31))))) (.node (.node (.node (.leaf (19)) (.leaf (44))) (.node (.leaf (26)) (.leaf (33)))) (.node (.node (.leaf (3)) (.leaf (23))) (.node (.leaf (21)) (.leaf (12)))))) (.node (.node (.node (.node (.leaf (17)) (.leaf (26))) (.node (.leaf (40)) (.leaf (31)))) (.node (.node (.leaf (33)) (.leaf (17))) (.node (.leaf (54)) (.leaf (33))))) (.node (.node (.node (.leaf (26)) (.leaf (33))) (.node (.leaf (33)) (.leaf (38)))) (.node (.node (.leaf (21)) (.leaf (12))) (.node (.leaf (35)) (.leaf (17))))))) (.node (.node (.node (.node (.node (.leaf (19)) (.leaf (44))) (.node (.leaf (26)) (.leaf (33)))) (.node (.node (.leaf (26)) (.leaf (33))) (.node (.leaf (33)) (.leaf (38))))) (.node (.node (.node (.leaf (35)) (.leaf (56))) (.node (.leaf (19)) (.leaf (35)))) (.node (.node (.leaf (19)) (.leaf (35))) (.node (.leaf (14)) (.leaf (19)))))) (.node (.node (.node (.node (.leaf (3)) (.leaf (23))) (.node (.leaf (21)) (.leaf (12)))) (.node (.node (.leaf (21)) (.leaf (12))) (.node (.leaf (35)) (.leaf (17))))) (.node (.node (.node (.leaf (19)) (.leaf (35))) (.node (.leaf (14)) (.leaf (19)))) (.node (.node (.leaf (14)) (.leaf (19))) (.node (.leaf (21)) (.leaf (4)))))))))

/-- Precomputed 256-entry optimal reconstruction recipe table paired with
`simpleMinCostTrie` so `optSimpleOfTable` builds an exact shortest formula. -/
def simpleRecipeTrie : Trie8 SimpleRecipe :=
  .node (.node (.node (.node (.node (.node (.node (.node (.leaf (.ff)) (.leaf (.and 3 85))) (.node (.leaf (.and 3 170)) (.leaf (.and 15 51)))) (.node (.node (.leaf (.and 5 204)) (.leaf (.and 15 85))) (.node (.leaf (.and 7 238)) (.leaf (.and 15 119))))) (.node (.node (.node (.leaf (.and 10 204)) (.leaf (.and 11 221))) (.node (.leaf (.and 15 170)) (.leaf (.and 15 187)))) (.node (.node (.leaf (.and 15 204)) (.leaf (.and 15 221))) (.node (.leaf (.and 15 238)) (.leaf (.neg 240)))))) (.node (.node (.node (.node (.leaf (.and 17 240)) (.leaf (.and 51 85))) (.node (.leaf (.and 19 250)) (.leaf (.and 51 95)))) (.node (.node (.leaf (.and 21 252)) (.leaf (.and 63 85))) (.node (.leaf (.and 23 254)) (.leaf (.and 31 119))))) (.node (.node (.node (.leaf (.and 63 216)) (.leaf (.and 59 221))) (.node (.leaf (.and 95 186)) (.leaf (.and 95 187)))) (.node (.node (.leaf (.and 63 220)) (.leaf (.and 63 221))) (.node (.leaf (.and 31 254)) (.leaf (.neg 224))))))) (.node (.node (.node (.node (.node (.leaf (.and 34 240)) (.leaf (.and 35 245))) (.node (.leaf (.and 51 170)) (.leaf (.and 51 175)))) (.node (.node (.leaf (.and 63 228)) (.leaf (.and 47 245))) (.node (.leaf (.and 119 174)) (.leaf (.and 119 175))))) (.node (.node (.node (.leaf (.and 42 252)) (.leaf (.and 43 253))) (.node (.leaf (.and 63 170)) (.leaf (.and 47 187)))) (.node (.node (.leaf (.and 63 236)) (.leaf (.and 47 253))) (.node (.leaf (.and 63 238)) (.leaf (.neg 208)))))) (.node (.node (.node (.node (.leaf (.and 51 240)) (.leaf (.and 51 245))) (.node (.leaf (.and 51 250)) (.leaf (.neg 204)))) (.node (.node (.leaf (.and 63 244)) (.leaf (.and 63 245))) (.node (.leaf (.and 55 254)) (.leaf (.neg 200))))) (.node (.node (.node (.leaf (.and 63 248)) (.leaf (.and 59 253))) (.node (.leaf (.and 63 250)) (.leaf (.neg 196)))) (.node (.node (.leaf (.and 63 252)) (.leaf (.and 63 253))) (.node (.leaf (.and 63 254)) (.leaf (.neg 192)))))))) (.node (.node (.node (.node (.node (.node (.leaf (.and 68 240)) (.leaf (.and 69 243))) (.node (.leaf (.and 95 226)) (.leaf (.and 79 243)))) (.node (.node (.leaf (.and 85 204)) (.leaf (.and 85 207))) (.node (.leaf (.and 119 206)) (.leaf (.and 119 207))))) (.node (.node (.node (.leaf (.and 76 250)) (.leaf (.and 75 221))) (.node (.leaf (.and 95 234)) (.leaf (.and 79 251)))) (.node (.node (.leaf (.and 95 204)) (.leaf (.and 79 221))) (.node (.leaf (.and 95 238)) (.leaf (.neg 176)))))) (.node (.node (.node (.node (.leaf (.and 85 240)) (.leaf (.and 85 243))) (.node (.leaf (.and 95 242)) (.leaf (.and 95 243)))) (.node (.node (.leaf (.and 85 252)) (.leaf (.neg 170))) (.node (.leaf (.and 87 254)) (.leaf (.neg 168))))) (.node (.node (.node (.leaf (.and 95 248)) (.leaf (.and 93 251))) (.node (.leaf (.and 95 250)) (.leaf (.and 95 251)))) (.node (.node (.leaf (.and 95 252)) (.leaf (.neg 162))) (.node (.leaf (.and 95 254)) (.leaf (.neg 160))))))) (.node (.node (.node (.node (.node (.leaf (.and 102 240)) (.leaf (.and 99 245))) (.node (.leaf (.and 119 234)) (.leaf (.and 115 239)))) (.node (.node (.leaf (.and 119 236)) (.leaf (.and 117 239))) (.node (.leaf (.and 119 238)) (.leaf (.and 119 239))))) (.node (.node (.node (.leaf (.and 106 252)) (.leaf (.and 111 249))) (.node (.leaf (.and 127 234)) (.leaf (.and 127 235)))) (.node (.node (.leaf (.and 127 236)) (.leaf (.and 127 237))) (.node (.leaf (.and 127 238)) (.leaf (.neg 144)))))) (.node (.node (.node (.node (.leaf (.and 119 240)) (.leaf (.and 115 245))) (.node (.leaf (.and 119 250)) (.leaf (.neg 140)))) (.node (.node (.leaf (.and 119 252)) (.leaf (.neg 138))) (.node (.leaf (.and 119 254)) (.leaf (.neg 136))))) (.node (.node (.node (.leaf (.and 127 248)) (.leaf (.and 127 249))) (.node (.leaf (.and 127 250)) (.leaf (.neg 132)))) (.node (.node (.leaf (.and 127 252)) (.leaf (.neg 130))) (.node (.leaf (.and 127 254)) (.leaf (.neg 128))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (.and 136 240)) (.leaf (.and 139 245))) (.node (.leaf (.and 138 243)) (.leaf (.and 143 243)))) (.node (.node (.leaf (.and 140 245)) (.leaf (.and 143 245))) (.node (.leaf (.and 135 238)) (.leaf (.and 143 247))))) (.node (.node (.node (.leaf (.and 170 204)) (.leaf (.neg 118))) (.node (.leaf (.and 170 207)) (.leaf (.and 187 207)))) (.node (.node (.leaf (.and 175 204)) (.leaf (.and 175 221))) (.node (.leaf (.and 143 238)) (.leaf (.neg 112)))))) (.node (.node (.node (.node (.leaf (.and 153 240)) (.leaf (.and 179 221))) (.node (.leaf (.and 147 250)) (.leaf (.and 179 223)))) (.node (.node (.leaf (.and 149 252)) (.leaf (.and 191 213))) (.node (.leaf (.and 159 246)) (.leaf (.and 159 247))))) (.node (.node (.node (.leaf (.neg 103)) (.leaf (.and 187 221))) (.node (.leaf (.and 186 223)) (.leaf (.and 187 223)))) (.node (.node (.leaf (.and 191 220)) (.leaf (.and 191 221))) (.node (.leaf (.and 190 223)) (.leaf (.neg 96))))))) (.node (.node (.node (.node (.node (.leaf (.and 170 240)) (.leaf (.neg 94))) (.node (.leaf (.and 170 243)) (.leaf (.and 175 243)))) (.node (.node (.leaf (.neg 91)) (.leaf (.and 175 245))) (.node (.leaf (.and 174 247)) (.leaf (.and 175 247))))) (.node (.node (.node (.leaf (.and 170 252)) (.leaf (.and 171 253))) (.node (.leaf (.var 2)) (.leaf (.neg 84)))) (.node (.node (.leaf (.neg 83)) (.leaf (.and 175 253))) (.node (.leaf (.neg 81)) (.leaf (.neg 80)))))) (.node (.node (.node (.node (.leaf (.and 187 240)) (.leaf (.and 187 245))) (.node (.leaf (.and 179 250)) (.leaf (.neg 76)))) (.node (.node (.leaf (.and 191 244)) (.leaf (.and 191 245))) (.node (.leaf (.and 190 247)) (.leaf (.neg 72))))) (.node (.node (.node (.leaf (.neg 71)) (.leaf (.and 187 253))) (.node (.leaf (.neg 69)) (.leaf (.neg 68)))) (.node (.node (.leaf (.and 191 252)) (.leaf (.and 191 253))) (.node (.leaf (.neg 65)) (.leaf (.neg 64)))))))) (.node (.node (.node (.node (.node (.node (.leaf (.and 204 240)) (.leaf (.neg 62))) (.node (.leaf (.neg 61)) (.leaf (.and 207 243)))) (.node (.node (.leaf (.and 204 245)) (.leaf (.and 207 245))) (.node (.leaf (.and 206 247)) (.leaf (.and 207 247))))) (.node (.node (.node (.leaf (.and 204 250)) (.leaf (.and 205 251))) (.node (.leaf (.neg 53)) (.leaf (.and 207 251)))) (.node (.node (.leaf (.var 1)) (.leaf (.neg 50))) (.node (.leaf (.neg 49)) (.leaf (.neg 48)))))) (.node (.node (.node (.node (.leaf (.and 221 240)) (.leaf (.and 221 243))) (.node (.leaf (.and 223 242)) (.leaf (.and 223 243)))) (.node (.node (.leaf (.and 213 252)) (.leaf (.neg 42))) (.node (.leaf (.and 222 247)) (.leaf (.neg 40))))) (.node (.node (.node (.leaf (.neg 39)) (.leaf (.and 221 251))) (.node (.leaf (.and 223 250)) (.leaf (.and 223 251)))) (.node (.node (.leaf (.neg 35)) (.leaf (.neg 34))) (.node (.leaf (.neg 33)) (.leaf (.neg 32))))))) (.node (.node (.node (.node (.node (.leaf (.and 238 240)) (.leaf (.and 239 241))) (.node (.leaf (.neg 29)) (.leaf (.and 239 243)))) (.node (.node (.leaf (.neg 27)) (.leaf (.and 239 245))) (.node (.leaf (.and 238 247)) (.leaf (.and 239 247))))) (.node (.node (.node (.leaf (.and 234 252)) (.leaf (.and 235 253))) (.node (.leaf (.neg 21)) (.leaf (.neg 20)))) (.node (.node (.leaf (.neg 19)) (.leaf (.neg 18))) (.node (.leaf (.neg 17)) (.leaf (.neg 16)))))) (.node (.node (.node (.node (.leaf (.var 0)) (.leaf (.neg 14))) (.node (.leaf (.neg 13)) (.leaf (.neg 12)))) (.node (.node (.leaf (.neg 11)) (.leaf (.neg 10))) (.node (.leaf (.neg 9)) (.leaf (.neg 8))))) (.node (.node (.node (.leaf (.neg 7)) (.leaf (.neg 6))) (.node (.leaf (.neg 5)) (.leaf (.neg 4)))) (.node (.node (.leaf (.neg 3)) (.leaf (.neg 2))) (.node (.leaf (.neg 1)) (.leaf (.tt)))))))))

/-- Looks up the exact minimal prefix-coded bit length for 3-variable truth
table `t` in `grammarAndNeg`. -/
def simpleMinCost (t : BitVec 8) : Nat := simpleMinCostTrie.lookup t

/-- Reconstructs a concrete shortest `SimpleFormula` for truth table `t` by
following the recipe pointers stored in `simpleRecipeTrie` (bounded by `fuel`). -/
def buildOptimalSimpleAux : Nat → BitVec 8 → SimpleFormula
  | 0, _ => .ff
  | fuel + 1, t =>
    match simpleRecipeTrie.lookup t with
    | .ff => .ff
    | .tt => .tt
    | .var i => .var i
    | .neg a => .neg (buildOptimalSimpleAux fuel (BitVec.ofNat 8 a))
    | .and a b => .and (buildOptimalSimpleAux fuel (BitVec.ofNat 8 a))
                       (buildOptimalSimpleAux fuel (BitVec.ofNat 8 b))

/-- Returns the certified minimal-bit-length `SimpleFormula` (`AND/NOT`) for any
3-variable truth table `t : BitVec 8`. -/
def optSimpleOfTable (t : BitVec 8) : SimpleFormula :=
  buildOptimalSimpleAux 8 t

/-- Returns the certified minimal-bit-length `DualFormula` (`OR/NOT`) for any
3-variable truth table `t : BitVec 8`, computed cleanly via De Morgan duality. -/
def optDualOfTable (t : BitVec 8) : DualFormula :=
  flipToDual (optSimpleOfTable (flipTable t))

/-- Verifies all five single-table invariants for truth table `n`:
1. `optSimpleOfTable t` actually evaluates to `t`.
2. Its encoded bit length equals `simpleMinCost t`.
3. `simpleMinCost t ≤ 70` (maximum cost across all 256 tables).
4. Negating `t` costs at most `+2` bits (`simpleMinCost (~~~t) ≤ c + 2`).
5. Taking the De Morgan dual `flipTable t` costs at most `+8` bits. -/
def checkSingleEntry (n : Nat) : Bool :=
  let t := BitVec.ofNat 8 n
  let f := optSimpleOfTable t
  let c := simpleMinCost t
  (tableOfFn f.eval == t) &&
  (f.bitLen == c) &&
  (c ≤ 70) &&
  (simpleMinCost (~~~t) ≤ c + 2) &&
  (simpleMinCost (flipTable t) ≤ c + 8)

/-- Checks `checkSingleEntry` across a 16-entry slice starting at `base`
(keeping kernel recursion depth ≤ 16). -/
def checkSingleBlock16 (base : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 => checkSingleEntry (base + rem) && checkSingleBlock16 base rem

/-- Checks `checkSingleBlock16` across all 16 blocks covering `0..255`. -/
def checkAll256Single : Nat → Bool
  | 0 => true
  | blk + 1 => checkSingleBlock16 (blk * 16) 16 && checkAll256Single blk

/-- Exhaustive kernel computation confirming all 256 truth tables satisfy `checkSingleEntry`. -/
theorem checkAll256Single_true : checkAll256Single 16 = true := by decide

/-- Soundness lemma unfolding `checkSingleBlock16` to individual entries. -/
private theorem checkSingleBlock16_sound (base : Nat) :
    ∀ k, checkSingleBlock16 base k = true → ∀ j, j < k → checkSingleEntry (base + j) = true := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro h j hj
    unfold checkSingleBlock16 at h
    simp only [Bool.and_eq_true] at h
    by_cases hEq : j = m
    · subst hEq; exact h.1
    · exact ih h.2 j (by omega)

/-- Soundness lemma unfolding `checkAll256Single` to every `n < 256`. -/
private theorem checkAll256Single_sound :
    ∀ b, checkAll256Single b = true → ∀ n, n < b * 16 → checkSingleEntry n = true := by
  intro b
  induction b with
  | zero => intro _ n hn; omega
  | succ m ih =>
    intro h n hn
    unfold checkAll256Single at h
    simp only [Bool.and_eq_true] at h
    by_cases hHi : m * 16 ≤ n
    · have hOff : n - m * 16 < 16 := by omega
      have hRes := checkSingleBlock16_sound (m * 16) 16 h.1 (n - m * 16) hOff
      have hAdd : m * 16 + (n - m * 16) = n := by omega
      rw [hAdd] at hRes
      exact hRes
    · exact ih h.2 n (by omega)

/-- Certified universal single-table properties for every `t : BitVec 8`:
correctness of `optSimpleOfTable t`, exact bit-length match, `≤ 70` ceiling,
`+2`-bit negation subadditivity, and `+8`-bit De Morgan dual gap. -/
private theorem all256Single_prop (t : BitVec 8) :
    tableOfFn (optSimpleOfTable t).eval = t ∧
    (optSimpleOfTable t).bitLen = simpleMinCost t ∧
    simpleMinCost t ≤ 70 ∧
    simpleMinCost (~~~t) ≤ simpleMinCost t + 2 ∧
    simpleMinCost (flipTable t) ≤ simpleMinCost t + 8 := by
  have hEnt := checkAll256Single_sound 16 checkAll256Single_true t.toNat (by have := t.isLt; omega)
  unfold checkSingleEntry at hEnt
  have ht : BitVec.ofNat 8 t.toNat = t := BitVec.eq_of_toNat_eq (by simp)
  simp only [ht, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hEnt
  exact ⟨hEnt.1.1.1.1, hEnt.1.1.1.2, hEnt.1.1.2, hEnt.1.2, hEnt.2⟩

/-- Checks subadditivity of conjunction (`simpleMinCost (ta &&& tb) ≤ 2 + ca + cb`)
for one ordered pair `(a, b)`, exploiting symmetry (`b < a` skipped) and the
certified global `70`-bit ceiling. -/
def checkAndPair (a b : Nat) : Bool :=
  if b < a then true
  else
    let ta := BitVec.ofNat 8 a
    let tb := BitVec.ofNat 8 b
    let ca := simpleMinCost ta
    let cb := simpleMinCost tb
    if 70 ≤ 2 + ca + cb then true else simpleMinCost (ta &&& tb) ≤ 2 + ca + cb

/-- 16-entry inner block checker for conjunction optimality along row `a`. -/
def checkAndRowBlk16 (a baseB : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 => checkAndPair a (baseB + rem) && checkAndRowBlk16 a baseB rem

/-- Full 256-column row checker for conjunction optimality at fixed `a`. -/
def checkAndRow (a : Nat) : Nat → Bool
  | 0 => true
  | blkB + 1 => checkAndRowBlk16 a (blkB * 16) 16 && checkAndRow a blkB

/-- 16-row outer block checker for conjunction optimality starting at `baseA`. -/
def checkAndBlk16 (baseA : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 => checkAndRow (baseA + rem) 16 && checkAndBlk16 baseA rem

/-- Top-level 16×16-blocked checker verifying conjunction optimality across all
`256 × 256 = 65,536` truth-table pairs. -/
def checkAllAndBlocks : Nat → Bool
  | 0 => true
  | blkA + 1 => checkAndBlk16 (blkA * 16) 16 && checkAllAndBlocks blkA

-- 16 independent decidable block certificates (rows 0..255 in chunks of 16)
-- keeping each kernel `decide` call fast and stack-safe.
private theorem checkAndBlk_0 : checkAndBlk16 0 16 = true := by decide
private theorem checkAndBlk_1 : checkAndBlk16 16 16 = true := by decide
private theorem checkAndBlk_2 : checkAndBlk16 32 16 = true := by decide
private theorem checkAndBlk_3 : checkAndBlk16 48 16 = true := by decide
private theorem checkAndBlk_4 : checkAndBlk16 64 16 = true := by decide
private theorem checkAndBlk_5 : checkAndBlk16 80 16 = true := by decide
private theorem checkAndBlk_6 : checkAndBlk16 96 16 = true := by decide
private theorem checkAndBlk_7 : checkAndBlk16 112 16 = true := by decide
private theorem checkAndBlk_8 : checkAndBlk16 128 16 = true := by decide
private theorem checkAndBlk_9 : checkAndBlk16 144 16 = true := by decide
private theorem checkAndBlk_10 : checkAndBlk16 160 16 = true := by decide
private theorem checkAndBlk_11 : checkAndBlk16 176 16 = true := by decide
private theorem checkAndBlk_12 : checkAndBlk16 192 16 = true := by decide
private theorem checkAndBlk_13 : checkAndBlk16 208 16 = true := by decide
private theorem checkAndBlk_14 : checkAndBlk16 224 16 = true := by decide
private theorem checkAndBlk_15 : checkAndBlk16 240 16 = true := by decide

/-- Combines all 16 block certificates to prove conjunction optimality across
every pair `(ta, tb) : BitVec 8 × BitVec 8`. -/
theorem checkAllAndBlocks_true : checkAllAndBlocks 16 = true := by
  simp [checkAllAndBlocks, checkAndBlk_0, checkAndBlk_1, checkAndBlk_2, checkAndBlk_3,
    checkAndBlk_4, checkAndBlk_5, checkAndBlk_6, checkAndBlk_7, checkAndBlk_8, checkAndBlk_9,
    checkAndBlk_10, checkAndBlk_11, checkAndBlk_12, checkAndBlk_13, checkAndBlk_14, checkAndBlk_15]

/-- Soundness helper unfolding `checkAndRowBlk16`. -/
private theorem checkAndRowBlk16_sound (a baseB : Nat) :
    ∀ k, checkAndRowBlk16 a baseB k = true → ∀ j, j < k → checkAndPair a (baseB + j) = true := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro h j hj
    unfold checkAndRowBlk16 at h
    simp only [Bool.and_eq_true] at h
    by_cases hEq : j = m
    · subst hEq; exact h.1
    · exact ih h.2 j (by omega)

/-- Soundness helper unfolding `checkAndRow`. -/
private theorem checkAndRow_sound (a : Nat) :
    ∀ b, checkAndRow a b = true → ∀ y, y < b * 16 → checkAndPair a y = true := by
  intro b
  induction b with
  | zero => intro _ y hy; omega
  | succ m ih =>
    intro h y hy
    unfold checkAndRow at h
    simp only [Bool.and_eq_true] at h
    by_cases hHi : m * 16 ≤ y
    · have hRes := checkAndRowBlk16_sound a (m * 16) 16 h.1 (y - m * 16) (by omega)
      have hAdd : m * 16 + (y - m * 16) = y := by omega
      rw [hAdd] at hRes
      exact hRes
    · exact ih h.2 y (by omega)

/-- Soundness helper unfolding `checkAndBlk16`. -/
private theorem checkAndBlk16_sound (baseA : Nat) :
    ∀ k, checkAndBlk16 baseA k = true → ∀ j, j < k → checkAndRow (baseA + j) 16 = true := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro h j hj
    unfold checkAndBlk16 at h
    simp only [Bool.and_eq_true] at h
    by_cases hEq : j = m
    · subst hEq; exact h.1
    · exact ih h.2 j (by omega)

/-- Soundness helper unfolding `checkAllAndBlocks`. -/
private theorem checkAllAndBlocks_sound :
    ∀ b, checkAllAndBlocks b = true → ∀ x, x < b * 16 → checkAndRow x 16 = true := by
  intro b
  induction b with
  | zero => intro _ x hx; omega
  | succ m ih =>
    intro h x hx
    unfold checkAllAndBlocks at h
    simp only [Bool.and_eq_true] at h
    by_cases hHi : m * 16 ≤ x
    · have hRes := checkAndBlk16_sound (m * 16) 16 h.1 (x - m * 16) (by omega)
      have hAdd : m * 16 + (x - m * 16) = x := by omega
      rw [hAdd] at hRes
      exact hRes
    · exact ih h.2 x (by omega)

/-- Soundness helper turning `checkAndPair a b = true` (for `a ≤ b`) into the
numeric inequality `simpleMinCost (ta &&& tb) ≤ 2 + simpleMinCost ta + simpleMinCost tb`. -/
private theorem checkAndPair_implies_le {a b : Nat} (hLe : a ≤ b) (hOk : checkAndPair a b = true) :
    simpleMinCost (BitVec.ofNat 8 a &&& BitVec.ofNat 8 b) ≤
      2 + simpleMinCost (BitVec.ofNat 8 a) + simpleMinCost (BitVec.ofNat 8 b) := by
  unfold checkAndPair at hOk
  have hNotLt : ¬ (b < a) := by omega
  simp only [hNotLt, ↓reduceIte] at hOk
  split_ifs at hOk with hBig
  · have hMax := (all256Single_prop (BitVec.ofNat 8 a &&& BitVec.ofNat 8 b)).2.2.1
    omega
  · exact of_decide_eq_true hOk

/-- Conjunction subadditivity over ALL `BitVec 8` pairs (handles both `ta ≤ tb`
and `tb < ta` by commutativity of bitwise AND). -/
theorem simpleMinCost_and_le (ta tb : BitVec 8) :
    simpleMinCost (ta &&& tb) ≤ 2 + simpleMinCost ta + simpleMinCost tb := by
  by_cases hLe : ta.toNat ≤ tb.toNat
  · have hRow := checkAllAndBlocks_sound 16 checkAllAndBlocks_true ta.toNat (by have := ta.isLt; omega)
    have hPair := checkAndRow_sound ta.toNat 16 hRow tb.toNat (by have := tb.isLt; omega)
    have hRes := checkAndPair_implies_le hLe hPair
    simpa [BitVec.ofNat_toNat] using hRes
  · have hRow := checkAllAndBlocks_sound 16 checkAllAndBlocks_true tb.toNat (by have := tb.isLt; omega)
    have hPair := checkAndRow_sound tb.toNat 16 hRow ta.toNat (by have := ta.isLt; omega)
    have hRes := checkAndPair_implies_le (by omega) hPair
    have hComm : ta &&& tb = tb &&& ta := BitVec.and_comm ta tb
    rw [hComm]
    simpa [BitVec.ofNat_toNat, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hRes

/-- **Universal Optimality Lower Bound (`grammarAndNeg`).**
Plain English: Proves by structural induction on ANY arbitrarily large
`SimpleFormula φ` that `simpleMinCost (tableOfFn φ.eval) ≤ φ.bitLen`. Thus
no clever formula in the entire infinite language `SimpleFormula` can ever beat
the bit length stored in `simpleMinCostTrie`! -/
theorem simpleMinCost_le_bitLen (φ : SimpleFormula) :
    simpleMinCost (tableOfFn φ.eval) ≤ φ.bitLen := by
  induction φ with
  | tt => decide
  | ff => decide
  | var i => fin_cases i <;> decide
  | neg φ ih =>
    have hTab : tableOfFn (SimpleFormula.neg φ).eval = ~~~(tableOfFn φ.eval) := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      let kf : Fin 8 := ⟨k, hk⟩
      change (tableOfFn (SimpleFormula.neg φ).eval).getLsbD kf.val = (~~~(tableOfFn φ.eval)).getLsbD kf.val
      rw [tableOfFn_getLsbD_fin, BitVec.getLsbD_not]
      simp [kf.isLt, SimpleFormula.eval]
      exact (tableOfFn_getLsbD_fin φ.eval kf).symm
    rw [hTab]
    have hNeg := (all256Single_prop (tableOfFn φ.eval)).2.2.2.1
    have hLen : (SimpleFormula.neg φ).bitLen = 2 + φ.bitLen := by
      unfold SimpleFormula.bitLen
      simp [SimpleFormula.encodeBits]
      omega
    omega
  | and φ ψ ih₁ ih₂ =>
    have hTab : tableOfFn (SimpleFormula.and φ ψ).eval = tableOfFn φ.eval &&& tableOfFn ψ.eval := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      let kf : Fin 8 := ⟨k, hk⟩
      change (tableOfFn (SimpleFormula.and φ ψ).eval).getLsbD kf.val =
        (tableOfFn φ.eval &&& tableOfFn ψ.eval).getLsbD kf.val
      rw [tableOfFn_getLsbD_fin, BitVec.getLsbD_and, tableOfFn_getLsbD_fin, tableOfFn_getLsbD_fin]
      rfl
    rw [hTab]
    have hAnd := simpleMinCost_and_le (tableOfFn φ.eval) (tableOfFn ψ.eval)
    have hLen : (SimpleFormula.and φ ψ).bitLen = 2 + φ.bitLen + ψ.bitLen := by
      unfold SimpleFormula.bitLen
      simp only [SimpleFormula.encodeBits, List.length_append, List.length_cons, List.length_nil]
    omega

/-- **Universal Optimality Lower Bound (`grammarOrNeg`).**
Plain English: Transfers the universal lower bound to every `DualFormula ψ`
(`OR/NOT` basis) via the exact length-preserving De Morgan bijection `flipToSimple`. -/
theorem dualMinCost_le_bitLen (ψ : DualFormula) :
    simpleMinCost (flipTable (tableOfFn ψ.eval)) ≤ ψ.bitLen := by
  have h1 := simpleMinCost_le_bitLen (flipToSimple ψ)
  have hLen : (flipToSimple ψ).bitLen = ψ.bitLen := flipToSimple_bitLen ψ
  have hTab : tableOfFn (flipToSimple ψ).eval = flipTable (tableOfFn ψ.eval) := by
    rw [flipTable_tableOfFn]
    congr 1
    funext r
    exact flipToSimple_eval ψ r
  rw [hTab, hLen] at h1
  exact h1

/-- **Certified Exact `8`-Bit Compiler (`AND/NOT` -> `OR/NOT`).**
Plain English: Compiles any `SimpleFormula φ` into an optimal semantically
equivalent `DualFormula` adding at most `8` bits in the worst case across all
256 truth tables. -/
def concreteTranslationGH : GrammarTranslation grammarAndNeg grammarOrNeg where
  compile φ := optDualOfTable (tableOfFn φ.eval)
  overhead := 8
  preservesSemantics φ r := by
    unfold grammarOrNeg grammarAndNeg optDualOfTable
    dsimp only
    rw [flipToDual_eval]
    have hEq := (all256Single_prop (flipTable (tableOfFn φ.eval))).1
    have hL : (optSimpleOfTable (flipTable (tableOfFn φ.eval))).eval (fun i => !(r i)) =
        (flipTable (tableOfFn φ.eval)).getLsbD (idxOfRow (fun i => !(r i))).val := by
      have hT := tableOfFn_getLsbD (optSimpleOfTable (flipTable (tableOfFn φ.eval))).eval (fun i => !(r i))
      rw [← hT, hEq]
    rw [hL, flipTable_tableOfFn, tableOfFn_getLsbD]
    have hInv : (fun i => !(!(r i))) = r := by funext i; simp
    rw [hInv]
    simp
  lengthBound φ := by
    unfold grammarOrNeg grammarAndNeg optDualOfTable
    dsimp only
    rw [flipToDual_bitLen, (all256Single_prop (flipTable (tableOfFn φ.eval))).2.1]
    have hGap := (all256Single_prop (tableOfFn φ.eval)).2.2.2.2
    have hLb := simpleMinCost_le_bitLen φ
    omega

/-- **Certified Exact `8`-Bit Compiler (`OR/NOT` -> `AND/NOT`).**
Plain English: Compiles any `DualFormula ψ` into an optimal semantically
equivalent `SimpleFormula` adding at most `8` bits in the worst case. Together
with `concreteTranslationGH`, the exact two-model codebook spread is `8 + 8 = 16` bits. -/
def concreteTranslationHG : GrammarTranslation grammarOrNeg grammarAndNeg where
  compile ψ := optSimpleOfTable (tableOfFn ψ.eval)
  overhead := 8
  preservesSemantics ψ r := by
    unfold grammarOrNeg grammarAndNeg
    dsimp only
    have hEq := (all256Single_prop (tableOfFn ψ.eval)).1
    have hBit := congrArg (fun bv : BitVec 8 => bv.getLsbD (idxOfRow r).val) hEq
    rw [tableOfFn_getLsbD, tableOfFn_getLsbD] at hBit
    exact hBit
  lengthBound ψ := by
    unfold grammarOrNeg grammarAndNeg
    dsimp only
    rw [(all256Single_prop (tableOfFn ψ.eval)).2.1]
    have hGap := (all256Single_prop (flipTable (tableOfFn ψ.eval))).2.2.2.2
    rw [flipTable_involutive] at hGap
    have hLb := dualMinCost_le_bitLen ψ
    omega

/-- Certifies that `optSimpleOfTable t` is genuinely a shortest formula
(`IsMinimalCode`) for truth table `t` in `grammarAndNeg`. -/
theorem optSimpleOfTable_isMinimal (t : BitVec 8) :
    IsMinimalCode grammarAndNeg (fun r => t.getLsbD (idxOfRow r).val) (optSimpleOfTable t) := by
  refine ⟨?_, ?_⟩
  · intro r
    have hEq := (all256Single_prop t).1
    have hBit := congrArg (fun bv : BitVec 8 => bv.getLsbD (idxOfRow r).val) hEq
    rw [tableOfFn_getLsbD] at hBit
    exact hBit
  · intro ψ hSem
    dsimp only [grammarAndNeg] at hSem
    have hTab : tableOfFn ψ.eval = t := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      let kf : Fin 8 := ⟨k, hk⟩
      change (tableOfFn ψ.eval).getLsbD kf.val = t.getLsbD kf.val
      rw [tableOfFn_getLsbD_fin, hSem (rowOfIdx kf), idxOfRow_rowOfIdx kf]
    have hLen := (all256Single_prop t).2.1
    have hLb := simpleMinCost_le_bitLen ψ
    rw [hTab] at hLb
    unfold grammarAndNeg
    dsimp only
    omega

/-- Certifies that `optDualOfTable t` is genuinely a shortest formula
(`IsMinimalCode`) for truth table `t` in `grammarOrNeg`. -/
theorem optDualOfTable_isMinimal (t : BitVec 8) :
    IsMinimalCode grammarOrNeg (fun r => t.getLsbD (idxOfRow r).val) (optDualOfTable t) := by
  refine ⟨?_, ?_⟩
  · intro r
    unfold grammarOrNeg optDualOfTable
    dsimp only
    rw [flipToDual_eval]
    have hEq := (all256Single_prop (flipTable t)).1
    have hBit := congrArg (fun bv : BitVec 8 => bv.getLsbD (idxOfRow (fun i => !(r i))).val) hEq
    rw [tableOfFn_getLsbD] at hBit
    rw [hBit, flipTable_getLsbD_fin]
    have hFlipIdx : (idxOfRow (fun i => !(r i))).val = 7 - (idxOfRow r).val := by
      cases h0 : r 0 <;> cases h1 : r 1 <;> cases h2 : r 2 <;> simp [idxOfRow, h0, h1, h2]
    rw [hFlipIdx]
    have hSub : 7 - (7 - (idxOfRow r).val) = (idxOfRow r).val := by
      have hR := (idxOfRow r).isLt
      omega
    rw [hSub]
    simp
  · intro ψ hSem
    dsimp only [grammarOrNeg] at hSem
    have hTab : tableOfFn ψ.eval = t := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      let kf : Fin 8 := ⟨k, hk⟩
      change (tableOfFn ψ.eval).getLsbD kf.val = t.getLsbD kf.val
      rw [tableOfFn_getLsbD_fin, hSem (rowOfIdx kf), idxOfRow_rowOfIdx kf]
    unfold grammarOrNeg optDualOfTable
    dsimp only
    rw [flipToDual_bitLen, (all256Single_prop (flipTable t)).2.1]
    have hLb := dualMinCost_le_bitLen ψ
    rw [hTab] at hLb
    exact hLb

/-- **Strictly Non-Vacuous Decisive Verdict Transfer Across Grammars.**
Plain English: Proves that the `16`-bit codebook-robustness margin is not an
impossible bar! Comparing `var 0` (`t = 240`, optimal length `3` bits) against
3-variable parity (`t = 150`, optimal length `70` bits) clears the full `16`-bit
spread (`3 + 16 = 19 < 70`), so `.favorsLeft` in `grammarAndNeg` provably
transfers to a strict shorter-length verdict in `grammarOrNeg` as well.
Boundary: Demonstrates that genuinely large simplicity separations survive
grammar changes, while small margins (`≤ 16` bits) stay safely `.undecided`. -/
theorem verdict_transfers_nonvacuous_example :
    let tVar0 : BitVec 8 := BitVec.ofNat 8 240
    let tParity3 : BitVec 8 := BitVec.ofNat 8 150
    let spread := concreteTranslationGH.overhead + concreteTranslationHG.overhead
    spread = 16 ∧
    (optSimpleOfTable tVar0).bitLen = 3 ∧
    (optSimpleOfTable tParity3).bitLen = 70 ∧
    evalCodebookRobustMargin (optSimpleOfTable tVar0).bitLen (optSimpleOfTable tParity3).bitLen spread = .favorsLeft ∧
    (optDualOfTable tVar0).bitLen < (optDualOfTable tParity3).bitLen := by
  intro tVar0 tParity3 spread
  have hSpr : spread = 16 := rfl
  have hL1 : (optSimpleOfTable tVar0).bitLen = 3 := by decide
  have hL2 : (optSimpleOfTable tParity3).bitLen = 70 := by decide
  have hFav : evalCodebookRobustMargin (optSimpleOfTable tVar0).bitLen (optSimpleOfTable tParity3).bitLen spread = .favorsLeft := by
    rw [hL1, hL2, hSpr]; decide
  have hTransfer := (verdict_transfers_between_grammars concreteTranslationGH concreteTranslationHG
    (optSimpleOfTable_isMinimal tVar0) (optDualOfTable_isMinimal tVar0)
    (optSimpleOfTable_isMinimal tParity3) (optDualOfTable_isMinimal tParity3)).2 hFav
  exact ⟨hSpr, hL1, hL2, hFav, hTransfer⟩

/-- Master verification bundle certifying every guarantee of the shared P5
mutation suite and prefix-coded clause grammar module: all 6 P5 mutation checks,
streaming prefix round-trips for both grammars, `.undecided` protection inside
the `16`-bit spread, certified `8`-bit bidirectional compilers, and non-vacuous
decisive transfer on `var 0` vs. parity. -/
theorem reductArenaAndClauseGrammar_master_verified :
    (satisfiesSharedP5 fixtureOriginal = true ∧
     satisfiesSharedP5 fixtureDuplicate = false ∧
     satisfiesSharedP5 fixtureSuccessor = false ∧
     satisfiesSharedP5 fixtureUnpaid = false ∧
     satisfiesSharedP5 fixtureSameIdWrongKind = false ∧
     satisfiesSharedP5 fixtureWrongIdOriginalKind = false) ∧
    (∀ φ tail, SimpleFormula.decodeAux φ.bitLen (φ.encodeBits ++ tail) = some (φ, tail)) ∧
    (∀ ψ tail, DualFormula.decodeAux ψ.bitLen (ψ.encodeBits ++ tail) = some (ψ, tail)) ∧
    (∀ (kL kR s : Nat), |(kL : Int) - (kR : Int)| ≤ (s : Int) →
      evalCodebookRobustMargin kL kR s = .undecided) ∧
    (concreteTranslationGH.overhead = 8 ∧ concreteTranslationHG.overhead = 8) ∧
    (∀ φ r, grammarOrNeg.eval (concreteTranslationGH.compile φ) r = grammarAndNeg.eval φ r) ∧
    (∀ ψ r, grammarAndNeg.eval (concreteTranslationHG.compile ψ) r = grammarOrNeg.eval ψ r) ∧
    (evalCodebookRobustMargin (optSimpleOfTable (BitVec.ofNat 8 240)).bitLen
      (optSimpleOfTable (BitVec.ofNat 8 150)).bitLen 16 = .favorsLeft ∧
     (optDualOfTable (BitVec.ofNat 8 240)).bitLen < (optDualOfTable (BitVec.ofNat 8 150)).bitLen) :=
  ⟨p5_shared_reduct_rejects_all_three_mutations,
   SimpleFormula.decode_encode_roundtrip,
   DualFormula.decode_encode_roundtrip,
   margin_inside_codebook_spread_undecided,
   ⟨rfl, rfl⟩,
   concreteTranslationGH.preservesSemantics,
   concreteTranslationHG.preservesSemantics,
   ⟨verdict_transfers_nonvacuous_example.2.2.2.1, verdict_transfers_nonvacuous_example.2.2.2.2⟩⟩

end DDF.Reality.ReductArenaAndClauseGrammar
