import FCBulk.Channels
import FCDual.Scatter
import FCDual.FactoredTables

/-! Each ordinary packet transfers integer amounts from every mask to its
union with one available generator. The other two packets collect changes
whose sources are absent or whose destinations are present in the cut. -/

namespace ThreeProblems.FCBulk

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

inductive Packet where
  | scalar (vs : List Nat)
  | join (g R : Nat)
  | fixed (present : Bool) (keys : List Nat) (src dest : Nat)

def lowMask (n : Nat) : Nat := (2^16-1) * column 40 n none

theorem lowMask_eq (n : Nat) : lowMask n = leastMask 16 (2^n) := by
  simp [lowMask, leastMask, lanes, ← column_sum, Finset.mul_sum, flag]

def capacity (n : Nat) : Nat := 2^(n+16)

def applyPacket (n gen : Nat) (ctx : Decisions) (st : Balance) : Packet → Option Balance
  | .scalar vs => runMoves (2^n) gen ctx st vs
  | .join g R =>
    if g < 2^n ∧ (gen.testBit g || ctx.yes.testBit g) = true ∧ R &&& lowMask n = R then
      some ⟨st.value + R - (scatter n g R : Int), st.bound + capacity n⟩
    else none
  | .fixed present keys src dest =>
    let selected := if present then dest else src
    let flags := if present then ctx.yes else ctx.no
    if keys.Nodup ∧ (keys.all fun i => decide (i < 2^n) && flags.testBit i) = true ∧
        src &&& lowMask n = src ∧ dest &&& lowMask n = dest ∧
        selected &&& keyMask 16 keys = selected ∧
        (present = true → src % (2^40-1) ≤ dest % (2^40-1)) then
      some ⟨st.value + src - (dest : Int), st.bound + capacity n⟩
    else none

theorem packetData (n R : Nat) (h : R &&& lowMask n = R) :
    ∃ f : Nat → Nat, (∀ a < 2^n, f a < 2^16) ∧ lanes (2^n) f = R := by
  rw [lowMask_eq] at h
  have lim : R &&& leastMask 16 (2^n) ≤ leastMask 16 (2^n) := Nat.and_le_right
  rw [h] at lim
  exact lanes_narrow _ _ _ (by decide) (lim.trans_lt
    (lanes_lt _ (fun _ => 2^16-1) (by intros; decide))) h

private theorem mass_cap (n : Nat) (f : Nat → Nat) (hf : ∀ i<2^n, f i < 2^16) :
    total (2^n) f ≤ capacity n := by
  unfold capacity
  rw [pow_add]
  exact total_bound _ _ _ (fun i hi => (hf i hi).le)

private theorem sum_small (n : Nat) (h : n≤10) : capacity n < 2^40-1 := by
  have h' : 2^(n+16) ≤ (2:Nat)^26 := Nat.pow_le_pow_right (by decide) (by omega)
  exact h'.trans_lt (by decide)

private theorem accepted {P : Prop} [Decidable P] {a b : Balance}
    (h : (if P then some a else none) = some b) : P ∧ b=a := by
  split at h <;> simp_all

theorem packet_sound {n : Nat} (hn : n≤10) {A w : List Nat} {ctx : Decisions} {x : Test n A}
    {st st' : Balance} {u : Packet} (hx : Fits ctx (member x))
    (base : lower (2^n) (member x) (cost w x) st)
    (ok : applyPacket n (maskOf A) ctx st u = some st') :
    lower (2^n) (member x) (cost w x) st' := by
  cases u with
  | scalar vs => exact runMoves_sound hx base ok
  | join g R =>
    simp only [applyPacket] at ok
    split at ok
    next hg =>
      cases ok
      obtain ⟨hg,guard,hr⟩ := hg
      obtain ⟨f,small,rep⟩ := packetData n R hr
      let dest := fun a => a ||| g
      have range : ∀ a < 2^n, dest a < 2^n := fun _ ha => Nat.or_lt_two_pow ha hg
      let delivered' := delivered (2^n) f dest
      have veq : (lanes (2^n) delivered' : Int) = (scatter n g R : Nat) := by
        rw [lanes_to_int, dot_delivered _ _ _ _ range, ← rep, scatter_sound hg (by omega : 16+n≤40) small]
        simp [price,Nat.shiftLeft_eq,dest]
      rw [← veq, ← rep]
      apply lower_channel base
      · exact fun i hi => (total_dominates _ _ i hi).trans (mass_cap n f small)
      · exact fun i _ => (delivered_le _ _ _ i).trans (mass_cap n f small)
      · rw [dot_delivered _ _ _ _ range]
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
        cases hit : member x i with
        | false => simpa [bitValue,hit] using bit_nonneg (member x) (dest i)
        | true =>
          have hb := (test_model n A w ctx x hx).join i g (Finset.mem_range.mp hi)
            (range i (Finset.mem_range.mp hi)) hit (by simpa [spec] using guard)
          simp [bitValue,dest,hit,hb]
    next => contradiction
  | fixed pres ks src dest =>
    simp only [applyPacket] at ok
    obtain ⟨h,rfl⟩ := accepted ok
    suffices hgoal : lower (2^n) (member x) (cost w x)
        ⟨st.value + src - (dest : Int), st.bound + capacity n⟩ by exact hgoal
    ·
      obtain ⟨nodup,keys,srcLow,destLow,supported,mass⟩ := h
      obtain ⟨f,sf,rf⟩ := packetData n src srcLow
      obtain ⟨g,sg,rg⟩ := packetData n dest destLow
      have good (i) (hi : i ∈ ks) : i < 2^n ∧ (if pres then ctx.yes else ctx.no).testBit i = true := by
        simpa using List.all_eq_true.mp keys i hi
      rw [keyMask_eq _ _ _ nodup (fun i hi => (good i hi).1)] at supported
      rw [← rf, ← rg]
      apply lower_channel base
      · exact fun i hi => (total_dominates _ _ i hi).trans (mass_cap n f sf)
      · exact fun i hi => (total_dominates _ _ i hi).trans (mass_cap n g sg)
      · cases pres with
        | false =>
          have supp := legal_support (f := f) (by decide : 16≤40) rf
            (fun i hi => (sf i hi).trans_le (by decide)) supported
          rw [cut_none _ _ _ (fun i hi fi => hx.2 _ ((good i (List.contains_iff_mem.mp (supp i hi fi))).2))]
          exact cut_nonneg _ _ _
        | true =>
          have supp := legal_support (f := g) (by decide : 16≤40) rg
            (fun i hi => (sg i hi).trans_le (by decide)) supported
          rw [cut_all _ _ _ (fun i hi gi => hx.1 _ ((good i (List.contains_iff_mem.mp (supp i hi gi))).2))]
          apply (cut_upper _ _ _).trans
          have comparison := mass rfl
          rw [←rf, ←rg,total_residue, total_residue, Nat.mod_eq_of_lt ((mass_cap n f sf).trans_lt (sum_small n hn)),
            Nat.mod_eq_of_lt ((mass_cap n g sg).trans_lt (sum_small n hn))] at comparison
          exact_mod_cast comparison

def runPackets (n gen : Nat) (ctx : Decisions) (st : Balance) :
    List Packet → Option Balance
  | [] => some st
  | p::ps => (applyPacket n gen ctx st p).bind fun next => runPackets n gen ctx next ps

theorem runPackets_sound {n : Nat} (hn : n≤10) {A w : List Nat} {ctx : Decisions} {x : Test n A}
    {st st' : Balance} {ps : List Packet} (hx : Fits ctx (member x))
    (base : lower (2^n) (member x) (cost w x) st)
    (ok : runPackets n (maskOf A) ctx st ps = some st') :
    lower (2^n) (member x) (cost w x) st' := by
  induction ps generalizing st with
  | nil => cases ok; exact base
  | cons p ps ih =>
    simp only [runPackets,Option.bind_eq_some_iff] at ok
    obtain ⟨mid,hm,hn'⟩ := ok
    exact ih (packet_sound hn hx base hm) hn'

abbrev PacketTree := ProofTree (List Packet) Unit

def packetCheck (n : Nat) (A w group : List Nat) (codes tables : Nat → Nat)
    (root : Balance) (tr : PacketTree) : Bool :=
  (List.range n).any (fun i => decide (0 < pointWeight w i)) &&
    fastGroup n A w group codes tables && decide (n ≤ 10) &&
    (root.value == compactValue n w) && decide (compactBound n w ≤ root.bound) &&
    verifyTree (2^n) (fun j => readImage n (tables j)) (runPackets n (maskOf A)) leafOK
      (fun _ st => st) (fun _ st => st) tr {} group root

theorem packet_forces {n : Nat} {A w group : List Nat} {codes tables : Nat → Nat}
    {root : Balance} {tr : PacketTree} (ok : packetCheck n A w group codes tables root tr = true) :
    ¬HasDeficientExtension (maskFamily n A) := by
  simp only [packetCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hw,hgroup⟩,hn⟩,hvalue⟩,hbound⟩,checked⟩ := ok
  obtain ⟨i,hi,wp⟩ := List.any_eq_true.mp hw
  have hp := List.mem_range.mp hi
  apply forcesOfRows ⟨i,hp,of_decide_eq_true wp⟩
  intro x
  apply verifyTree_sound (inv := fun _ y st => lower (2^n) (member y) (cost w y) st)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ hy h hm => runPackets_sound hn hy h hm)
    (fun _ _ _ _ _ h he => leaf_sound h he)
    (tableSym (by omega) hgroup) (fun y _ => compact_lower hvalue hbound y)
    checked x (root_fits x)

#print axioms packet_forces

end ThreeProblems.FCBulk
