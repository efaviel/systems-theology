import DDF.Kernel.TextLogic.Consequences
import DDF.Kernel.TextLogic.Corpus
import DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace

/-! Interpretive links pair a finite textual experiment with an independent theorem.
The Stage 1 dossiers store names and do not import these proofs. -/

namespace DDF.Kernel.TextLogicBridge
open TextLogic.Overlay
open DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace

theorem hardening_sequence_raw : TextHolds Corpus.hardening_sequence [] := by
  unfold TextHolds
  rw [← checkEntails_iff]
  decide

theorem willing_gap_raw : TextHolds Corpus.willing_gap [] := by
  unfold TextHolds
  rw [← checkEntails_iff]
  decide

theorem paired_agency_raw : TextHolds Corpus.paired_agency [] := by
  unfold TextHolds
  rw [← checkEntails_iff]
  decide

theorem son_frees_raw : TextHolds Corpus.son_frees [] := by
  unfold TextHolds
  rw [← checkEntails_iff]
  decide

theorem willing_across_voices :
    ProfileInvariant Corpus.willing_gap.p Corpus.willing_gap.gs ∧
    ∀ tags : List String, TextHolds Corpus.willing_gap
      ((Experiment.mk Corpus.willing_gap.tags Corpus.willing_gap.p).project tags) := by
  refine ⟨stable_of_certificate _ rfl, fun _ => ?_⟩
  exact willing_gap_raw

theorem explicit_testimony_frontier :
    Corpus.explicit_testimony.tags = ["Short", "Long", "Law", "Struggle", "Voice"] ∧
    Frontier Corpus.explicit_testimony [[1, 3], [1, 2]] [[2, 3], [1]]
      [([1, 3], 1, some [3]), ([1, 3], 3, some [1]), ([1, 2], 1, some [2]), ([1, 2], 2, some [1])] := by
  refine ⟨rfl,?_⟩
  unfold Frontier
  rw [Corpus.explicit_testimony.checked]
  rfl

theorem assisted_attention_frontier :
    Corpus.assisted_attention.tags = ["Synergy", "Initiation", "Arc", "Lexical"] ∧
    Frontier Corpus.assisted_attention [[1, 2], [0, 2]] [[2], [0, 1]]
      [([1, 2], 1, some [2]), ([1, 2], 2, some [1]), ([0, 2], 0, some [2]), ([0, 2], 2, some [0])] := by
  refine ⟨rfl,?_⟩
  unfold Frontier
  rw [Corpus.assisted_attention.checked]
  rfl

theorem tracking_variance_frontier_joint :
    Coupled Corpus.faculty (type_of% (@tracking_variance_frontier)) :=
  transport _ (@tracking_variance_frontier)

theorem intervention_separation_joint :
    Coupled Corpus.perfected (type_of% (@intervention_separation)) :=
  transport _ (@intervention_separation)

theorem willing_execution_separation_joint :
    Coupled Corpus.willing_gap (type_of% (@willing_execution_separation)) :=
  transport _ (@willing_execution_separation)

theorem bifurcation_joint :
    Coupled Corpus.material_response (type_of% (@bifurcation)) :=
  transport _ (@bifurcation)

theorem origin_underdetermination_joint :
    Coupled Corpus.prior_response (type_of% (@origin_underdetermination)) :=
  transport _ (@origin_underdetermination)

theorem single_order_transfer_joint :
    Coupled Corpus.conditional_return (type_of% (@single_order_transfer.{0})) :=
  transport _ (@single_order_transfer.{0})

theorem infinity_order_transfer_joint :
    Coupled Corpus.conditional_return (type_of% (@infinity_order_transfer.{0})) :=
  transport _ (@infinity_order_transfer.{0})

theorem settlement_countermodels_joint :
    Coupled Corpus.conditional_return (type_of% (@settlement_countermodels)) :=
  transport _ (@settlement_countermodels)

theorem assent_countermodels_joint :
    Coupled Corpus.assisted_attention (type_of% (@assent_countermodels)) :=
  transport _ (@assent_countermodels)

end DDF.Kernel.TextLogicBridge
