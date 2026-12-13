import FCBulk.CheckedNodes

/-! A proposed literal target matrix is checked once before gathering its
rows. The accumulated balance is then checked against the node snapshot. -/

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual ThreeProblems.FCDual.Residual FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false

structure RootWitness where
  rows : Array Nat
  source : Nat
  target : Nat

def proposedRoot (c : RootMatrix) (st : Balance) (t : RootWitness) : Option Balance :=
  let row := fun (i : Nat) => t.rows[i]?.getD 0
  let W := 40*2^c.n
  if (List.range c.count).all (fun q => row q &&& lowMask c.n == row q) &&
      (stackRows W c.count row == t.source) &&
      (matrixScatter c.n c.masks t.source == t.target) then
    some ⟨st.value + (gather W c.count t.source : Nat) - (gather W c.count t.target : Nat),
      st.bound + (c.count : Int)*capacity c.n⟩
  else none

theorem proposedRoot_ok {c : RootMatrix} {st fin : Balance} {t : RootWitness}
    (h : proposedRoot c st t = some fin) (ctx : Decisions) :
    rootStep c ctx st t.rows = some fin := by
  simp only [proposedRoot] at h
  split at h
  next hb =>
    obtain ⟨⟨h0,h1⟩,h2⟩ := Bool.and_eq_true_iff.mp hb |>.imp_left Bool.and_eq_true_iff.mp
    rw [beq_iff_eq] at h1 h2
    simpa [rootStep,h0,h1,h2] using h
  next => contradiction

structure CachedNode where
  roots : Option RootWitness
  extra : List Packet
  result : Balance

def CachedNode.plain (q : CachedNode) : NodeCheck :=
  ⟨(q.roots.toList.map (fun d => Combined.roots d.rows)) ++ [.moves q.extra],q.result⟩

def cachedNode (c : RootMatrix) (gen : Nat) (ctx : Decisions) (st : Balance) (q : CachedNode) :
    Option Balance :=
  let start := match q.roots with
    | none => some st
    | some d => proposedRoot c st d
  if start.bind (fun base => runPackets c.n gen ctx base q.extra) = some q.result then
    some q.result
  else none

theorem cached_to_plain {c : RootMatrix} {gen : Nat} {ctx : Decisions} {st fin : Balance}
    {q : CachedNode} (h : cachedNode c gen ctx st q = some fin) :
    checkNode c gen ctx st q.plain = some fin := by
  rcases q with ⟨roots,extra,result⟩
  cases roots with
  | none =>
    simpa [cachedNode,checkNode,CachedNode.plain,runChanges,combinedStep] using h
  | some t =>
    cases eq : proposedRoot c st t with
    | none => simp [cachedNode,eq] at h
    | some mid =>
      simpa [cachedNode,checkNode,CachedNode.plain,runChanges,combinedStep,eq,
        proposedRoot_ok eq ctx] using h

def cachedMachine (c : RootMatrix) (A : List Nat) (tables : Nat → Nat) :
    Machine Balance CachedNode Unit :=
  ⟨2^c.n,fun j => readImage c.n (tables j),cachedNode c (maskOf A),leafOK,
    fun _ st => st,fun _ st => st⟩

def plainTree : ProofTree CachedNode Unit → ProofTree NodeCheck Unit
  | .leaf l => .leaf l
  | .update q t => .update q.plain (plainTree t)
  | .split s a b => .split s (plainTree a) (plainTree b)

theorem plain_accept {c : RootMatrix} {A : List Nat} {tables : Nat → Nat}
    {tr : ProofTree CachedNode Unit} {ctx : Decisions} {group : List Nat} {st : Balance}
    (ok : (cachedMachine c A tables).accept tr ctx group st = true) :
    (checkpointMachine c A tables).accept (plainTree tr) ctx group st = true := by
  induction tr generalizing ctx group st with
  | leaf => exact ok
  | update q t ih =>
    cases h : cachedNode c (maskOf A) ctx st q with
    | none => simp [Machine.accept,cachedMachine,verifyTree,h] at ok
    | some mid =>
      have next := ih (ctx := ctx) (group := group) (st := mid)
        (by simpa [Machine.accept,cachedMachine,verifyTree,h] using ok)
      simpa [Machine.accept,checkpointMachine,plainTree,verifyTree,cached_to_plain h] using next
  | split s incl excl ihp ihm =>
    simp only [Machine.accept,cachedMachine,verifyTree,Bool.and_eq_true] at ok
    simp only [Machine.accept,checkpointMachine,plainTree,verifyTree,Bool.and_eq_true]
    exact ⟨⟨ok.1.1,ihp ok.1.2⟩,ihm ok.2⟩

theorem cached_forces {c : RootMatrix} {A w group : List Nat} {codes tables : Nat → Nat}
    {seed : Balance} {tr : ProofTree CachedNode Unit}
    (hmeta : matrixMetadata c A w group codes tables seed = true)
    (ok : (cachedMachine c A tables).accept tr {} group seed = true) :
    ¬HasDeficientExtension (maskFamily c.n A) := checkpoint_forces hmeta (plain_accept ok)

open Lean Meta Elab Term

elab "rootWitness% " n:num m:num gens:num bits:num k:num data:num : term => do
  let width := n.getNat
  let N := 2^width
  let count := m.getNat
  let addr := bits.getNat
  let mut rows := Array.replicate count 0
  let mut src := 0
  let mut target := 0
  let mut raw := data.getNat
  for _ in [:k.getNat] do
    let index := raw % (2^addr)
    let amount := (raw >>> addr) % 65536
    let q := index >>> width
    if q ≥ count then throwError "invalid source-matrix row"
    let a := index % N
    let g := (gens.getNat >>> (width*q)) % N
    rows := rows.modify q fun s => s + (amount <<< (40*a))
    src := src + (amount <<< (40*index))
    target := target + (amount <<< (40*(q*N+(a ||| g))))
    raw := raw >>> (addr+16)
  if raw != 0 then throwError "trailing root-matrix data"
  let rs ← mkArrayLit (mkConst ``Nat) (rows.map mkNatLit).toList
  return mkAppN (mkConst ``RootWitness.mk) #[rs,mkNatLit src,mkNatLit target]

end ThreeProblems.FCBulk
