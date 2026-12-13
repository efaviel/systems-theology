import DDF.Kernel.ExpandedTextualCorpusSynthesis

/-!
# Combined source loss and reach changes

The experiment deletes Ecclesiastes 9:11-12 before compiling, or keeps
it. Independently it can restrict either Job 42:7-17 or John 9:1-7 to its
particular episode. All other tags and the default branches stay fixed.
Repeat the strongest perturbation in the expanded corpus, including an
ablation of the additional positive witnesses.
-/

namespace DDF.Kernel.JointScopeSensitivity

open DDF.Kernel.ForwardPremiseCompiler
open DDF.Kernel.ExpandedTextualCorpusSynthesis
open DDF.Kernel.MeaningExtraction

def stress (corpus : List ParsedSemanticClause) (eccl john job : Bool) :=
  let remaining := corpus.filter fun c => eccl || c.sourceId != "SRC.CC.ECCL.9.11-12"
  let g := if john then remaining else
    retagClauseReach "SRC.NT.JA.JOHN.9.1-7" .specificEpisode remaining
  let h := if job then g else retagClauseReach "SRC.SE3.JOB.42.7-17" .specificEpisode g
  compileCorpusFormulas .strictScoped [] h

def verdicts (fs : List LinguisticFormula) :=
  (synthesizeAtomStatus fs .innocentSufferPresently,
   synthesizeAtomStatus fs .strictPresentRetribution)

set_option maxRecDepth 32768 in
/-- The direct negative witness can defeat the universal without making
the model assert the distinct positive atom. -/
theorem original_cube (eccl john job : Bool) :
    verdicts (stress canonicalSemanticCorpus eccl john job) =
      if eccl || john then (.forcedTrue, .forcedFalse)
      else if job then (.openHinge, .forcedFalse)
      else (.unconstrained, .unconstrained) := by
  cases eccl <;> cases john <;> cases job <;> decide +kernel

theorem job_alone_leaves_two_models :
    let fs := stress canonicalSemanticCorpus false false true
    (∃ M, satisfiesAll fs M ∧ M .innocentSufferPresently = true) ∧
    (∃ M, satisfiesAll fs M ∧ M .innocentSufferPresently = false) := by
  apply synthesizeAtomStatus_openHinge_sound
  exact congrArg Prod.fst (original_cube false false true)

def ablate (ps73 ps146 rom8 : Bool) :=
  expandedCanonicalSemanticCorpus.filter fun c =>
    (ps73 || c.sourceId != "SRC.OT.WP.PS.73.1-28") &&
    (ps146 || c.sourceId != "SRC.SE3.PS.146.3-9") &&
    (rom8 || c.sourceId != "SRC.NT.ROM.8.18-25")

set_option maxRecDepth 32768 in
/-- Each of the three new positive assignments is independently sufficient
under the combined perturbation. Removing all three loses that entailment. -/
theorem expanded_cube (ps73 ps146 rom8 : Bool) :
    verdicts (stress (ablate ps73 ps146 rom8) false false false) =
      if ps73 || ps146 || rom8 then (.forcedTrue, .forcedFalse)
      else (.openHinge, .forcedFalse) := by
  cases ps73 <;> cases ps146 <;> cases rom8 <;> decide +kernel

end DDF.Kernel.JointScopeSensitivity
