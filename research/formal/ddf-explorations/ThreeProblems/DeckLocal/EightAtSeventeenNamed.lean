import DeckLocal.EightAtSeventeenClasses0
import DeckLocal.EightAtSeventeenClasses1
import DeckLocal.EightAtSeventeenClasses2
import DeckLocal.EightAtSeventeenClasses3
import DeckLocal.EightAtSeventeenClasses4
import DeckLocal.EightAtSeventeenSymmetryCases
import DeckLocal.EightAtSeventeenDoubleMatching
import DeckLocal.EightAtSeventeenUniverseAll
import DeckLocal.EightAtSeventeenReduction

namespace DeckLocal.EightAtSeventeen

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def short : List Packets.Packet :=
  Packets.batch0 ++ Packets.batch1 ++ Packets.batch2 ++ Packets.batch3 ++ Packets.batch4

private theorem short_checked : short.all Packets.accepted = true := by
  simp only [short,List.all_append,Packets.batch0_accepted,Packets.batch1_accepted,Packets.batch2_accepted,
    Packets.batch3_accepted,Packets.batch4_accepted,Bool.and_true]

private def roster := short.map Packets.Packet.index ++
  Symmetry.named.map (fun q => q.data.index) ++ [798,1312,7516]

theorem certificate_counts : short.length = 762 ∧ Symmetry.named.length = 36 ∧ Universe.names.length = 801 := by
  decide +kernel

private theorem roster_complete : Universe.names.all (fun i => roster.contains i) = true := by decide +kernel

theorem named_recovers_with_cycle (cycle : Reconstructs 798) {i : ℕ} (known : i ∈ Universe.names) : Reconstructs i := by
  have member : i ∈ roster := List.contains_iff_mem.mp ((List.all_eq_true.mp roster_complete) i known)
  simp only [roster,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (⟨p,hp,rfl⟩|⟨q,hq,rfl⟩)|h
  · intro r s _ _ deck free cr onto pr
    exact Packets.reconstruct deck (by decide) p ((List.all_eq_true.mp short_checked) _ hp) free cr onto pr
  · intro r s _ _ deck free cr onto pr
    exact Symmetry.reconstruct deck (by decide) q ((List.all_eq_true.mp Symmetry.named_ok) _ hq) free cr onto pr
  · rcases h with rfl|rfl|rfl
    · exact @cycle
    · exact @crown_recovers
    · exact @DoubleMatching.reconstruct

theorem connected_given_cycle (cycle : Reconstructs 798) : ConnectedEight := by
  apply reduce_catalogue
  intro i free connected
  rcases Universe.accounts_for i free connected with h|rig
  · exact @named_recovers_with_cycle @cycle _ h
  · exact @rigid_recovers _ rig

#print axioms connected_given_cycle

end DeckLocal.EightAtSeventeen
