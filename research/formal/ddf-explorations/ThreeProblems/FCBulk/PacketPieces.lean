import FCBulk.PacketData
import FCPositive.Signed

/-! Exact integer states at tree boundaries permit separate kernel checks. -/

namespace ThreeProblems.FCBulk

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def packetMachine (n : Nat) (A : List Nat) (tables : Nat → Nat) :
    Machine Balance (List Packet) Unit :=
  ⟨2^n, fun i => readImage n (tables i), runPackets n (maskOf A), leafOK,
    fun _ st => st, fun _ st => st⟩

theorem packetsOfPieces {n : Nat} {A w group : List Nat} {codes tables : Nat → Nat}
    {root : Balance} {tr : PacketTree} (hn : n≤10)
    (hmeta : signedMetadata n A w group codes tables root = true)
    (ok : (packetMachine n A tables).accept tr {} group root = true) :
    ¬HasDeficientExtension (maskFamily n A) := by
  apply packet_forces (w := w) (group := group) (codes := codes) (tables := tables)
    (root := root) (tr := tr)
  unfold signedMetadata at hmeta
  simp only [packetCheck,Bool.and_eq_true,decide_eq_true_eq]
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hmeta
  exact ⟨⟨⟨⟨⟨hmeta.1.1.1,hmeta.1.1.2⟩,hn⟩,hmeta.1.2⟩,hmeta.2⟩,ok⟩

end ThreeProblems.FCBulk
