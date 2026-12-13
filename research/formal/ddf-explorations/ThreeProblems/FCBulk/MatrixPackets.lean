import FCBulk.PacketData
import FCBulk.Gather
import FCDual.MatrixScatter

/-! All root-generator transports in one node can share the same packed
coordinate sweeps. Their rows occupy disjoint blocks of a natural number. -/

namespace ThreeProblems.FCBulk

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

private theorem lower_root_rows {n : Nat} (hn : n≤10) {A w : List Nat} {ctx : Decisions}
    {x : Test n A} {st : Balance} (m : Nat) (gs R : Nat → Nat)
    (hg : ∀ q < m, gs q < 2^n ∧ gs q ∈ A)
    (hr : ∀ q < m, R q &&& lowMask n = R q) (hx : Fits ctx (member x))
    (base : lower (2^n) (member x) (cost w x) st) :
    lower (2^n) (member x) (cost w x)
      ⟨st.value + (total m R : Int) - (total m (fun q => scatter n (gs q) (R q)) : Int),
        st.bound + (m : Int) * capacity n⟩ := by
  induction m with
  | zero => simpa [total] using base
  | succ m ih =>
    have prev := ih (fun q hq => hg q (by omega)) (fun q hq => hr q (by omega))
    have eg := hg m (by omega)
    have enabled := (maskOf_bit A (gs m)).mpr eg.2
    have result := packet_sound (ctx := ctx) (x := x) (u := .join (gs m) (R m))
      (st' := ⟨st.value + (total m R : Int) - (total m (fun q => scatter n (gs q) (R q)) : Int)
        + (R m : Int) - (scatter n (gs m) (R m) : Int), st.bound + (m : Int)*capacity n + capacity n⟩)
      hn hx prev (by simp [applyPacket,eg.1,enabled,hr m (by omega)])
    convert result using 1
    simp [total,Finset.sum_range_succ,Nat.cast_add,add_mul]
    omega

structure RootMatrix where
  n : Nat
  count : Nat
  gen : Nat → Nat
  masks : Nat → Nat

def rootRows (n m packed : Nat) : Array Nat :=
  Array.ofFn fun i : Fin m => (packed >>> (40*2^n*i.val)) % (2^(40*2^n))

def rootStep (c : RootMatrix) (_ctx : Decisions) (st : Balance) (rs : Array Nat) : Option Balance :=
  let row := fun (i : Nat) => rs[i]?.getD 0
  let W := 40*2^c.n
  if (List.range c.count).all (fun q => row q &&& lowMask c.n == row q) then
    let R := stackRows W c.count row
    let T := matrixScatter c.n c.masks R
    some ⟨st.value + (gather W c.count R : Nat) - (gather W c.count T : Nat),
      st.bound + (c.count : Int)*capacity c.n⟩
  else none

theorem rootStep_sound {c : RootMatrix} {A w : List Nat} {ctx : Decisions} {x : Test c.n A}
    {st st' : Balance} {rs : Array Nat} (hn : c.n≤10)
    (hg : ∀ q < c.count, c.gen q < 2^c.n ∧ c.gen q ∈ A)
    (hc : ∀ j < c.n, c.masks j = matrixMask c.n c.count c.gen j)
    (hx : Fits ctx (member x)) (base : lower (2^c.n) (member x) (cost w x) st)
    (ok : rootStep c ctx st rs = some st') :
    lower (2^c.n) (member x) (cost w x) st' := by
  let row := fun (i : Nat) => rs[i]?.getD 0
  simp only [rootStep] at ok
  split at ok
  next hint =>
    cases ok
    have hr (q) (hq : q < c.count) : row q &&& lowMask c.n = row q := by
      simpa [row] using List.all_eq_true.mp hint q (List.mem_range.mpr hq)
    choose f small rep using fun q : Fin c.count => packetData c.n (row q) (hr _ q.isLt)
    let cells := fun q a => if h : q < c.count then f ⟨q,h⟩ a else 0
    have hh (q) (hq : q < c.count) (a) (ha : a < 2^c.n) : cells q a < 2^16 := by
      simpa [cells,hq] using small ⟨q,hq⟩ a ha
    have eqr (q) (hq : q < c.count) : lanes (2^c.n) (cells q) = row q := by
      simpa [cells,hq] using rep ⟨q,hq⟩
    have se (m : Nat) (g g' : Nat → Nat) (e : ∀ i < m,g i=g' i) :
        stackRows (40*2^c.n) m g = stackRows (40*2^c.n) m g' := by
      induction m generalizing g g' with
      | zero => rfl
      | succ m ih =>
        simp only [stackRows]
        rw [e 0 (by omega), ih _ _ (fun i hi => e (i+1) (by omega))]
    have mat := matrix_scatter hc (by omega : 16+c.n≤40) hh
    rw [se _ _ row eqr, se _ _ (fun q => scatter c.n (c.gen q) (row q))
      (fun q hq => congrArg (scatter c.n (c.gen q)) (eqr q hq))] at mat
    change lower (2^c.n) (member x) (cost w x) ⟨st.value + (gather _ _ (stackRows _ _ row) : Nat) -
      (gather _ _ (matrixScatter _ _ (stackRows _ _ row)) : Nat), _⟩
    rw [mat]
    rw [gather_stack _ _ _ (fun q hq => by
      rw [← eqr q hq]
      exact lanes_lt _ _ (fun a ha => (hh q hq a ha).trans_le (by decide)))]
    rw [gather_stack _ _ _ (fun q hq => by
      rw [← eqr q hq]
      obtain ⟨h,hb,ev,_⟩ := scatter_distribution (hg q hq).1 (by omega : 16+c.n≤40) (hh q hq)
      rw [←ev]
      exact lanes_lt _ _ (fun a ha => (hb a ha).trans_le (Nat.pow_le_pow_right (by decide) (by omega))))]
    exact lower_root_rows hn _ _ _ hg hr hx base
  next => contradiction

inductive Combined where
  | roots (rs : Array Nat)
  | moves (ps : List Packet)

def combinedStep (c : RootMatrix) (generators : Nat) (ctx : Decisions)
    (st : Balance) : Combined → Option Balance
  | .roots rs => rootStep c ctx st rs
  | .moves ps => runPackets c.n generators ctx st ps

abbrev MatrixTree := ProofTree Combined Unit

def matrixMetadata (c : RootMatrix) (A w group : List Nat)
    (codes tables : Nat → Nat) (root : Balance) : Bool :=
  (List.range c.n).any (fun i => decide (0 < pointWeight w i)) &&
    fastGroup c.n A w group codes tables && decide (c.n ≤ 10) &&
    (root.value == compactValue c.n w) && decide (compactBound c.n w ≤ root.bound) &&
    (List.range c.count).all (fun q => decide (c.gen q < 2^c.n) && (maskOf A).testBit (c.gen q)) &&
    (List.range c.n).all (fun j => c.masks j == matrixMask c.n c.count c.gen j)

theorem matrix_forces {c : RootMatrix} {A w group : List Nat} {codes tables : Nat → Nat}
    {root : Balance} {tr : MatrixTree}
    (hmeta : matrixMetadata c A w group codes tables root = true)
    (ok : verifyTree (2^c.n) (fun j => readImage c.n (tables j)) (combinedStep c (maskOf A)) leafOK
      (fun _ st => st) (fun _ st => st) tr {} group root = true) :
    ¬HasDeficientExtension (maskFamily c.n A) := by
  simp only [matrixMetadata,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨hpos,hsym⟩,hn⟩,hval⟩,hbound⟩,hg⟩,hm⟩ := hmeta
  obtain ⟨j,hj,wp⟩ := List.any_eq_true.mp hpos
  have hit := List.mem_range.mp hj
  have gens (q) (hq : q < c.count) : c.gen q < 2^c.n ∧ c.gen q ∈ A := by
    simpa using List.all_eq_true.mp hg q (List.mem_range.mpr hq)
  have masks (i) (hi : i < c.n) : c.masks i = matrixMask c.n c.count c.gen i := by
    simpa using List.all_eq_true.mp hm i (List.mem_range.mpr hi)
  apply forcesOfRows ⟨j,hit,of_decide_eq_true wp⟩
  intro x
  apply verifyTree_sound (inv := fun _ y st => lower (2^c.n) (member y) (cost w y) st)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ u _ _ hy h hrun => ?_) (fun _ _ _ _ _ h he => leaf_sound h he)
    (tableSym (by omega) hsym) (fun y _ => compact_lower hval hbound y)
    ok x (root_fits x)
  cases u with
  | roots rs => exact rootStep_sound hn gens masks hy h hrun
  | moves ps => exact runPackets_sound hn hy h hrun

#print axioms matrix_forces

end ThreeProblems.FCBulk
