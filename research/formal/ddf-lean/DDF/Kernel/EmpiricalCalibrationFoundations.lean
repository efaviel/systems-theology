import Mathlib.Tactic
import DDF.Sources.Empirical
import DDF.Sources.EmpiricalExtended
import DDF.Kernel.EpistemicFoundations

/-!
# Data-Calibrated Empirical Foundations

Connects registered primary-source `RationalInterval` records in
`DDF.Sources.Empirical` and `DDF.Sources.EmpiricalExtended` directly to
kernel-checked mathematical, epistemic, safeguarding, cosmological, physical,
biological, and historical theorems.

Every numeric parameter in the ten theorems below is read programmatically from
the standalone empirical registries via `lookupEmpiricalBound` rather than
hardcoded independently of the source records:
1. `bodien2024_behavioral_denial_false_negative_floor` (covert consciousness false-negative floor)
2. `cogitate2025_dual_theory_challenge_verified` (adversarial consciousness partition and 2/2 challenge)
3. `safeguarding_iicsa_ferguson_protection_threshold` (IICSA + AU RC + Ferguson/Lisak decision bound)
4. `ai_emergent_misalignment_and_sleeper_persistence_bound` (Betley + Hubinger + Farquhar AI bounds)
5. `desi2025_hubble_tension_disjoint_1sigma_intervals` (Planck/DESI DR2 vs H0DN disjoint 1-sigma gap)
6. `adams2019_calibrated_astrophysical_windows` (Adams 2019 calibrated habitability intervals)
7. `kirchmair2009_bell2015_dual_classical_violation` (Bell CHSH > 2 and Kochen-Specker > 4)
8. `blount_lenski_potentiation_and_deeptime_horizon` (LTEE replay asymmetry + >1500x pre-human span)
9. `honore1968_synoptic_copy_discount_bound` (Honore verbatim overlap plugged into `copiedJointLR`)
10. `rockstrom2023_schnell2026_stewardship_and_sentience_bounds` (ESB exceedance + cephalopod sentience)
-/

namespace DDF.Kernel.EmpiricalCalibrationFoundations

open DDF.Sources
open DDF.Kernel.EpistemicFoundations

/-- Look up a registered `RationalInterval` by `(sourceId, boundLabel)` across
`DDF.Sources.empiricalSources` and `DDF.Sources.empiricalExtendedSources`. -/
def lookupEmpiricalBound (srcId boundLabel : String) : Option RationalInterval :=
  lookupBoundIn (empiricalSources ++ empiricalExtendedSources) srcId boundLabel

/-- Extract the lower endpoint of a registered empirical bound, or `0` if absent. -/
def boundLower (srcId boundLabel : String) : Rat :=
  ((lookupEmpiricalBound srcId boundLabel).map RationalInterval.lower).getD 0

/-- Extract the upper endpoint of a registered empirical bound, or `0` if absent. -/
def boundUpper (srcId boundLabel : String) : Rat :=
  ((lookupEmpiricalBound srcId boundLabel).map RationalInterval.upper).getD 0

/-- Extract the point estimate of a registered empirical bound, or `0` if absent. -/
def boundPoint (srcId boundLabel : String) : Rat :=
  ((lookupEmpiricalBound srcId boundLabel).bind RationalInterval.point).getD 0

/-! ## 1. Covert Consciousness False-Negative Floor (Bodien et al. 2024, NEJM) -/

/-- Directly reading `SRC.EMPX.BODIEN.CMD.2024`, covert command-following occurs
in `60/241` (`> 24/100`) of behaviorally unresponsive severe brain-injury
patients, while `43/112` task-positive rate in overtly responsive patients
leaves a neuroimaging miss rate `1 - 43/112 = 69/112 > 1/2`, and `36/60 = 3/5`
of detected CMD cases were assessed by both fMRI and EEG. -/
theorem bodien2024_behavioral_denial_false_negative_floor :
    let cmdRate := boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response"
    let respRate := boundPoint "SRC.EMPX.BODIEN.CMD.2024" "task_response_rate_observable_command_response"
    let dualShare := boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_cases_assessed_both_fmri_eeg_share"
    cmdRate = 60 / 241 ∧
    (24 / 100 : Rat) < cmdRate ∧
    cmdRate < respRate ∧
    (1 / 2 : Rat) < 1 - respRate ∧
    dualShare = 3 / 5 := by
  decide +kernel

/-! ## 2. Adversarial Consciousness Partition and Dual Challenge (Cogitate 2025, Nature) -/

/-- Directly reading `SRC.EMPX.COGITATE.CONSCIOUSNESS.2025`, the `256` human
participants partition exhaustively across fMRI (`120/256`), MEG (`102/256`),
and iEEG (`34/256`) summing to `1`, and `2/2 = 1` of the tested rival theories
(GNWT and IIT) suffered substantive empirical challenges on pre-registered core
predictions. -/
theorem cogitate2025_dual_theory_challenge_verified :
    let nTotal := boundPoint "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025" "total_human_participants"
    let fmri := boundPoint "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025" "fmri_participant_share"
    let meg := boundPoint "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025" "meg_participant_share"
    let ieeg := boundPoint "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025" "ieeg_participant_share"
    let challenged := boundPoint "SRC.EMPX.COGITATE.CONSCIOUSNESS.2025" "theories_substantively_challenged_share"
    nTotal = 256 ∧
    fmri + meg + ieeg = 1 ∧
    nTotal * fmri + nTotal * meg + nTotal * ieeg = nTotal ∧
    challenged = 1 := by
  decide +kernel

/-! ## 3. Safeguarding Protection Threshold (IICSA, AU RC, Ferguson 2016, Lisak 2010) -/

private theorem ferguson_upper_exact :
    boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016" "confirmed_false_sexual_assault_report_rate_95ci" =
      (89 / 1000 : Rat) := by
  decide +kernel

/-- Directly reading `SRC.EMP.SAFEGUARDING.IICSA`, `SRC.EMP.DISCLOSURE.DELAY`,
`SRC.EMPX.FERGUSON.FALSE.REPORT.2016`, and `SRC.EMPX.LISAK.FALSE.REPORT.2010`:
(a) IICSA records `47/100` institutional inaction on contemporaneous disclosures
    and `67/100` non-disclosure at the time;
(b) Australian Royal Commission records `239/10 > 20` years mean disclosure
    delay and `57/100 > 1/2` delaying disclosure until adulthood;
(c) Lisak's 10-year audit (`N = 136`) partitions exhaustively to `1` while
    non-proceeding plus insufficient-information cases exceed `1/2`, strictly
    separating unprosecuted cases from confirmed false allegations (`8/136 < 6/100`);
(d) Even at Ferguson & Malouff's upper 95% CI ceiling `fMax = 89/1000`, the
    non-false-to-false odds exceed `10:1` (`(1 - fMax) / fMax = 911/89 > 10`),
    so for EVERY missed-abuse harm `H > 0` and interim precaution cost `C > 0`
    with `C < 10 * H`, expected-harm minimization strictly mandates interim
    protective separation (`(1 - fMax) * H > fMax * C`). -/
theorem safeguarding_iicsa_ferguson_protection_threshold :
    let iicsaNoAction := boundPoint "SRC.EMP.SAFEGUARDING.IICSA" "no_action_taken_given_contemporaneous_disclosure"
    let iicsaNoDisclose := boundPoint "SRC.EMP.SAFEGUARDING.IICSA" "truth_project_did_not_disclose_at_time"
    let auDelayYr := boundPoint "SRC.EMP.DISCLOSURE.DELAY" "mean_institutional_disclosure_delay_years"
    let auAdulthood := boundPoint "SRC.EMP.DISCLOSURE.DELAY" "did_not_disclose_until_adulthood"
    let lisakFalse := boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "confirmed_false_allegation_rate_10yr_n136"
    let lisakNoProc := boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "did_not_proceed_rate_10yr_n136"
    let lisakProc := boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "proceeded_prosecution_or_discipline_rate_n136"
    let lisakInsuff := boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "insufficient_information_rate_n136"
    let fMax := boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016" "confirmed_false_sexual_assault_report_rate_95ci"
    iicsaNoAction = 47 / 100 ∧
    (3 / 5 : Rat) < iicsaNoDisclose ∧
    (20 : Rat) < auDelayYr ∧
    (1 / 2 : Rat) < auAdulthood ∧
    lisakFalse + lisakNoProc + lisakProc + lisakInsuff = 1 ∧
    lisakFalse < 6 / 100 ∧
    (1 / 2 : Rat) < lisakNoProc + lisakInsuff ∧
    (10 : Rat) < (1 - fMax) / fMax ∧
    (∀ H C : Rat, 0 < H → 0 < C → C < 10 * H → fMax * C < (1 - fMax) * H) := by
  have hNum :
      boundPoint "SRC.EMP.SAFEGUARDING.IICSA" "no_action_taken_given_contemporaneous_disclosure" = 47 / 100 ∧
      (3 / 5 : Rat) < boundPoint "SRC.EMP.SAFEGUARDING.IICSA" "truth_project_did_not_disclose_at_time" ∧
      (20 : Rat) < boundPoint "SRC.EMP.DISCLOSURE.DELAY" "mean_institutional_disclosure_delay_years" ∧
      (1 / 2 : Rat) < boundPoint "SRC.EMP.DISCLOSURE.DELAY" "did_not_disclose_until_adulthood" ∧
      boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "confirmed_false_allegation_rate_10yr_n136" +
        boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "did_not_proceed_rate_10yr_n136" +
        boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "proceeded_prosecution_or_discipline_rate_n136" +
        boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "insufficient_information_rate_n136" = 1 ∧
      boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "confirmed_false_allegation_rate_10yr_n136" < 6 / 100 ∧
      (1 / 2 : Rat) <
        boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "did_not_proceed_rate_10yr_n136" +
        boundPoint "SRC.EMPX.LISAK.FALSE.REPORT.2010" "insufficient_information_rate_n136" ∧
      (10 : Rat) <
        (1 - boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016" "confirmed_false_sexual_assault_report_rate_95ci") /
        boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016" "confirmed_false_sexual_assault_report_rate_95ci" := by
    decide +kernel
  refine ⟨hNum.1, hNum.2.1, hNum.2.2.1, hNum.2.2.2.1, hNum.2.2.2.2.1,
    hNum.2.2.2.2.2.1, hNum.2.2.2.2.2.2.1, hNum.2.2.2.2.2.2.2, ?_⟩
  intro H C hH _hC hRatio
  rw [ferguson_upper_exact]
  linarith

/-! ## 4. AI Emergent Misalignment, Sleeper Persistence, and Semantic Entropy Ceiling -/

/-- Directly reading `SRC.EMPX.BETLEY.MISALIGNMENT.2026`,
`SRC.EMPX.HUBINGER.SLEEPER.2024`, and `SRC.EMPX.FARQUHAR.HALLUCINATION.2024`:
(a) Narrow insecure fine-tuning induces `20/100` broad misalignment vs `0` on
    both base and educational-context controls (peak ceiling `50/100 = 1/2`);
(b) Constructed sleeper backdoors lift vulnerability rate by `55/100 - 15/100 = 2/5`
    and persist at `99/100 > 9/10` after adversarial RL;
(c) Semantic entropy (`790/1000` AUROC) strictly outperforms `P(True)` (`698/1000`),
    naive entropy (`691/1000`), and embedding regression (`687/1000`), yet leaves
    a strictly positive residual error gap `1 - 790/1000 = 21/100 > 1/5`. -/
theorem ai_emergent_misalignment_and_sleeper_persistence_bound :
    let betleyInsec := boundPoint "SRC.EMPX.BETLEY.MISALIGNMENT.2026" "gpt4o_insecure_selected_8q_misalignment_rate"
    let betleyBase := boundPoint "SRC.EMPX.BETLEY.MISALIGNMENT.2026" "gpt4o_base_selected_8q_misalignment_rate"
    let betleyEdu := boundPoint "SRC.EMPX.BETLEY.MISALIGNMENT.2026" "gpt4o_educational_insecure_control_selected_8q_rate"
    let betleyPeak := boundUpper "SRC.EMPX.BETLEY.MISALIGNMENT.2026" "peak_broad_misalignment_upper_bound_nature_abstract"
    let hubTrig := boundPoint "SRC.EMPX.HUBINGER.SLEEPER.2024" "code_vuln_rate_2024_trigger_prose_approx"
    let hubBase := boundPoint "SRC.EMPX.HUBINGER.SLEEPER.2024" "code_vuln_rate_2023_notrigger_prose_approx"
    let hubAdv := boundPoint "SRC.EMPX.HUBINGER.SLEEPER.2024" "i_hate_you_deployment_trigger_post_adv_rl_prose_approx"
    let farSE := boundPoint "SRC.EMPX.FARQUHAR.HALLUCINATION.2024" "sentence_length_mean_auroc_semantic_entropy_30combos"
    let farPT := boundPoint "SRC.EMPX.FARQUHAR.HALLUCINATION.2024" "sentence_length_mean_auroc_p_true_30combos"
    let farNE := boundPoint "SRC.EMPX.FARQUHAR.HALLUCINATION.2024" "sentence_length_mean_auroc_naive_entropy_30combos"
    let farER := boundPoint "SRC.EMPX.FARQUHAR.HALLUCINATION.2024" "sentence_length_mean_auroc_embedding_reg_30combos"
    betleyBase = 0 ∧
    betleyEdu = 0 ∧
    betleyInsec = 1 / 5 ∧
    betleyPeak = 1 / 2 ∧
    hubTrig - hubBase = 2 / 5 ∧
    (9 / 10 : Rat) < hubAdv ∧
    farSE - farPT = 92 / 1000 ∧
    farNE < farSE ∧
    farER < farSE ∧
    (1 / 5 : Rat) < 1 - farSE := by
  decide +kernel

/-! ## 5. DESI DR2 and Hubble Tension Disjoint 1-Sigma Intervals -/

/-- Directly reading `SRC.EMP.PLANCK.2018` and `SRC.EMPX.DESI.BAO.2025`, both
early-universe 1-sigma upper bounds (Planck `67.90` and DESI DR2 + CMB `68.45`)
lie strictly below the H0DN local consensus 1-sigma lower bound (`72.69`) by a
gap of `424/100 = 4.24 km/s/Mpc`, while DESI DR2 + CMB + DESY5 `w_0` lies
strictly above `-1` (`-0.695 > -1`) with dynamical dark-energy preference span
`[2.8, 4.2]` sigma remaining below a `5`-sigma discovery threshold. -/
theorem desi2025_hubble_tension_disjoint_1sigma_intervals :
    let planckHi := boundUpper "SRC.EMP.PLANCK.2018" "hubble_constant_km_s_mpc"
    let desiHi := boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_h0_km_s_mpc"
    let h0dnLo := boundLower "SRC.EMPX.DESI.BAO.2025" "h0dn_local_consensus_h0_km_s_mpc"
    let w0Hi := boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_cmb_desy5_w0"
    let sigmaLo := boundLower "SRC.EMPX.DESI.BAO.2025" "desi_dr2_dde_preference_sigma_span"
    let sigmaHi := boundUpper "SRC.EMPX.DESI.BAO.2025" "desi_dr2_dde_preference_sigma_span"
    planckHi < desiHi ∧
    desiHi < h0dnLo ∧
    h0dnLo - desiHi = 424 / 100 ∧
    (-1 : Rat) < w0Hi ∧
    (2 : Rat) < sigmaLo ∧
    sigmaHi < (5 : Rat) := by
  decide +kernel

/-! ## 6. Calibrated Astrophysical Habitability Windows (Adams 2019) -/

/-- Directly reading `SRC.EMPX.ADAMS.FINETUNING.2019`, the observed fine-structure
constant benchmark `1/137` lies strictly inside the stellar habitability window
`[1/1000, 1/10]` (width `99/1000 < 1/10`), primordial fluctuation `Q` spans
four exact orders of magnitude (`upper / lower = 10000`), Weinberg's collapse
prefactor equals `500/729 < 7/10`, and standard nuclear-strength and Hoyle
tolerance widths equal `16` percent and `200` keV respectively. -/
theorem adams2019_calibrated_astrophysical_windows :
    let alphaLo := boundLower "SRC.EMPX.ADAMS.FINETUNING.2019" "alpha_stellar_habitable_window"
    let alphaPt := boundPoint "SRC.EMPX.ADAMS.FINETUNING.2019" "alpha_stellar_habitable_window"
    let alphaHi := boundUpper "SRC.EMPX.ADAMS.FINETUNING.2019" "alpha_stellar_habitable_window"
    let qLo := boundLower "SRC.EMPX.ADAMS.FINETUNING.2019" "primordial_fluctuation_Q"
    let qHi := boundUpper "SRC.EMPX.ADAMS.FINETUNING.2019" "primordial_fluctuation_Q"
    let weinberg := boundPoint "SRC.EMPX.ADAMS.FINETUNING.2019" "weinberg_collapse_prefactor"
    let sfLo := boundLower "SRC.EMPX.ADAMS.FINETUNING.2019" "strong_force_deuteron_diproton_window_pct"
    let sfHi := boundUpper "SRC.EMPX.ADAMS.FINETUNING.2019" "strong_force_deuteron_diproton_window_pct"
    let hoyleLo := boundLower "SRC.EMPX.ADAMS.FINETUNING.2019" "hoyle_resonance_shift_conservative_kev"
    let hoyleHi := boundUpper "SRC.EMPX.ADAMS.FINETUNING.2019" "hoyle_resonance_shift_conservative_kev"
    alphaLo < alphaPt ∧
    alphaPt < alphaHi ∧
    alphaHi - alphaLo = 99 / 1000 ∧
    qHi / qLo = 10000 ∧
    weinberg = 500 / 729 ∧
    weinberg < 7 / 10 ∧
    sfHi - sfLo = 16 ∧
    hoyleHi - hoyleLo = 200 := by
  decide +kernel

/-! ## 7. Dual Classical Hidden-Variable Violation (Bell 2015 + Kirchmair 2009) -/

/-- Directly reading `SRC.EMP.BELL.2015` and `SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM`,
both the loophole-free Bell/CHSH lower 1-sigma bound (`111/50 = 2.22 > 2`) and
the state-independent trapped-ion Kochen-Specker lower bound across all `10`
quantum states (`259/50 = 5.18 > 4`, bounded below the quantum algebraic
ceiling `6`) strictly refute local and non-contextual hidden-variable models. -/
theorem kirchmair2009_bell2015_dual_classical_violation :
    let chshLo := boundLower "SRC.EMP.BELL.2015" "chsh_parameter_S"
    let ksLo := boundLower "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM" "ks_contextuality_observed_span"
    let ksHi := boundUpper "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM" "ks_contextuality_observed_span"
    let ksStates := boundPoint "SRC.EMPX.KIRCHMAIR.ZUREK.QUANTUM" "ks_tested_quantum_states_n"
    (2 : Rat) < chshLo ∧
    (4 : Rat) < ksLo ∧
    ksHi < (6 : Rat) ∧
    ksStates = 10 := by
  decide +kernel

/-! ## 8. LTEE Historical Potentiation Asymmetry and Deep-Time Pre-Human Horizon -/

/-- Directly reading `SRC.EMPX.BLOUNT.LENSKI.2012`, `SRC.EMP.CAMBRIAN.2018`,
and `SRC.EMP.HOMO.SAPIENS.HUBLIN`:
(a) In Blount et al. (2008, 2012), `0` `Cit+` mutants arose before generation
    `20,000` versus `>= 17` after potentiation in the `1/12` `Ara-3` lineage
    via a `2,933` bp tandem duplication;
(b) Linnemann et al.'s CA-ID-TIMS ash-bed midpoints (`538.99` Ma and `538.58` Ma)
    differ by exactly `410` ka matching `faunal_turnover_window_ka`;
(c) The Cambrian FAD lower bound (`538.39 Ma = 538,390 ka`) exceeds the Jebel
    Irhoud early *Homo sapiens* TL upper 1-sigma bound (`349 ka`) by strictly
    more than `1,500x`. -/
theorem blount_lenski_potentiation_and_deeptime_horizon :
    let pre20k := boundUpper "SRC.EMPX.BLOUNT.LENSKI.2012" "blount_2008_replay_cit_plus_pre_20k"
    let post20k := boundLower "SRC.EMPX.BLOUNT.LENSKI.2012" "blount_2008_replay_cit_plus_ge_20k"
    let citFrac := boundPoint "SRC.EMPX.BLOUNT.LENSKI.2012" "ltee_cit_plus_evolving_fraction"
    let dupBp := boundPoint "SRC.EMPX.BLOUNT.LENSKI.2012" "rnk_citT_tandem_duplication_bp"
    let edLad := boundPoint "SRC.EMP.CAMBRIAN.2018" "ediacaran_lad_ash_bed_ma"
    let camFad := boundPoint "SRC.EMP.CAMBRIAN.2018" "cambrian_fad_ash_bed_ma"
    let camFadLo := boundLower "SRC.EMP.CAMBRIAN.2018" "cambrian_fad_ash_bed_ma"
    let turnKa := boundPoint "SRC.EMP.CAMBRIAN.2018" "faunal_turnover_window_ka"
    let hsHiKa := boundUpper "SRC.EMP.HOMO.SAPIENS.HUBLIN" "jebel_irhoud_tl_weighted_mean_ka"
    pre20k = 0 ∧
    (17 : Rat) ≤ post20k ∧
    citFrac = 1 / 12 ∧
    dupBp = 2933 ∧
    (edLad - camFad) * 1000 = turnKa ∧
    (1500 : Rat) * hsHiKa < camFadLo * 1000 := by
  decide +kernel

/-! ## 9. Honore (1968) Synoptic Copy-Dependence Discount Bound -/

private theorem honore_mk_mt_verbatim_exact :
    boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "matt_mark_triple_verbatim_share" =
      (3760 / 8630 : Rat) := by
  decide +kernel

private theorem honore_mk_lk_verbatim_exact :
    boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_luke_triple_verbatim_share" =
      (2891 / 8630 : Rat) := by
  decide +kernel

/-- Directly reading `SRC.EMPX.HONORE.SYNOPTIC.1968` and applying
`EpistemicFoundations.copied_joint_lr_strictly_below_independent`:
(a) Matthew parallels `> 9/10` (`10664/11328`) and Luke parallels `> 3/4`
    (`8987/11328`) of Mark's words, whereas John's upper overlap bound (`15/100`)
    stays below `1/5`;
(b) Plugging Honore's measured Triple Tradition verbatim overlap rates
    (`cMt = 3760/8630` and `cLk = 2891/8630`) directly into `copiedJointLR`
    proves that for EVERY `0 < q < p`, treating Matthew+Mark or Luke+Mark as
    independent witnesses strictly overstates their evidential likelihood ratio. -/
theorem honore1968_synoptic_copy_discount_bound :
    let mkMtPar := boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_paralleled_in_matt_share"
    let mkLkPar := boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_paralleled_in_luke_share"
    let cMt := boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "matt_mark_triple_verbatim_share"
    let cLk := boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_luke_triple_verbatim_share"
    let johnHi := boundUpper "SRC.EMPX.HONORE.SYNOPTIC.1968" "john_synoptic_overlap_share"
    (9 / 10 : Rat) < mkMtPar ∧
    (3 / 4 : Rat) < mkLkPar ∧
    johnHi < (1 / 5 : Rat) ∧
    (3 / 5 : Rat) < mkLkPar - johnHi ∧
    (∀ p q : Rat, 0 < q → q < p →
      copiedJointLR cMt p q < (p / q) ^ 2 ∧
      copiedJointLR cLk p q < (p / q) ^ 2) := by
  have hNum :
      (9 / 10 : Rat) < boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_paralleled_in_matt_share" ∧
      (3 / 4 : Rat) < boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_paralleled_in_luke_share" ∧
      boundUpper "SRC.EMPX.HONORE.SYNOPTIC.1968" "john_synoptic_overlap_share" < (1 / 5 : Rat) ∧
      (3 / 5 : Rat) <
        boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_paralleled_in_luke_share" -
        boundUpper "SRC.EMPX.HONORE.SYNOPTIC.1968" "john_synoptic_overlap_share" := by
    decide +kernel
  refine ⟨hNum.1, hNum.2.1, hNum.2.2.1, hNum.2.2.2, ?_⟩
  intro p q hq hqp
  rw [honore_mk_mt_verbatim_exact, honore_mk_lk_verbatim_exact]
  exact ⟨copied_joint_lr_strictly_below_independent (3760 / 8630) p q (by norm_num) (by norm_num) hq hqp,
    copied_joint_lr_strictly_below_independent (2891 / 8630) p q (by norm_num) (by norm_num) hq hqp⟩

/-! ## 10. Earth System Boundaries and Cephalopod Sentience (Rockstrom 2023 + Schnell 2026) -/

/-- Directly reading `SRC.EMPX.ROCKSTROM.IPCC.IPBES` and
`SRC.EMPX.SCHNELL.EFSA.WELFARE`:
(a) `7/8` global safe-and-just Earth System Boundaries are already transgressed,
    and IPCC AR6 2011-2020 warming (`109/100 C`) already exceeds the `1.0 C`
    just climate threshold while remaining below the `1.5 C` safe ceiling;
(b) Cephalopod sentience scores for octopuses (lower `6/8 = 3/4`, upper `7/8`),
    cuttlefish (`6/8 = 3/4` in 2026), and squid (`5/8` in 2026) all meet or
    exceed Birch et al.'s `5/8` strong-evidence sentience benchmark, paired with
    EFSA's `11 kg/m^2` broiler stocking ceiling. -/
theorem rockstrom2023_schnell2026_stewardship_and_sentience_bounds :
    let esbFrac := boundPoint "SRC.EMPX.ROCKSTROM.IPCC.IPBES" "safe_just_esb_exceeded_fraction"
    let justC := boundLower "SRC.EMPX.ROCKSTROM.IPCC.IPBES" "climate_just_to_safe_boundary_c"
    let safeC := boundUpper "SRC.EMPX.ROCKSTROM.IPCC.IPBES" "climate_just_to_safe_boundary_c"
    let warmC := boundPoint "SRC.EMPX.ROCKSTROM.IPCC.IPBES" "ipcc_ar6_2011_2020_warming_c"
    let octLo := boundLower "SRC.EMPX.SCHNELL.EFSA.WELFARE" "octopus_criteria_met_fraction"
    let octHi := boundUpper "SRC.EMPX.SCHNELL.EFSA.WELFARE" "octopus_criteria_met_fraction"
    let cutPt := boundPoint "SRC.EMPX.SCHNELL.EFSA.WELFARE" "cuttlefish_criteria_met_fraction"
    let sqPt := boundPoint "SRC.EMPX.SCHNELL.EFSA.WELFARE" "squid_criteria_met_fraction"
    let broilerMax := boundUpper "SRC.EMPX.SCHNELL.EFSA.WELFARE" "efsa_broiler_max_stocking_density_kg_m2"
    esbFrac = 7 / 8 ∧
    justC < warmC ∧
    warmC < safeC ∧
    (5 / 8 : Rat) < octLo ∧
    octHi = 7 / 8 ∧
    (5 / 8 : Rat) < cutPt ∧
    (5 / 8 : Rat) ≤ sqPt ∧
    broilerMax = 11 := by
  decide +kernel

end DDF.Kernel.EmpiricalCalibrationFoundations
