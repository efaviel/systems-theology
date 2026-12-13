# When proxy optimization reverses a gain

**Can true reward change direction more than once as a proxy improves?**

Start with [the four-policy Lean project](TurnsProof/README.md). The calculation checks three crossings of the same reward level. Compare the exact hypotheses with the cited theorem. The continuous example and general turn bounds are written arguments.

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Cite](../CITATIONS.bib) · [All papers](../README.md)

## Abstract

When can an initial gain from optimizing a proxy be followed by a fall below baseline? On a finite table, some full-support exponential tilt exhibits this reversal exactly when three policies in strictly increasing proxy order have a middle value greater than both outer values. We show that three policies also attain the largest positive intermediate gain consistent with a given baseline and minimum final loss. The maximum number of changes of direction depends on the longest alternating sequence of values across proxy levels. Four policies already permit two changes despite strict likelihood-ratio ordering and an increasing log score. We then examine separate decisions about which inputs to audit and how to assign distinct resources under incomplete information. An audit pass rate can improve while deployment error stays constant. A common assignment requires intersecting eligibility sets for each recipient before applying Hall's inequalities. We compute the number of universal spares needed and the exact minimax costs of one noisy question under three rules for sharing randomness.

## Results

* A strict middle peak across three distinct proxy levels characterizes reversal for some full-support prior. A discordant pair suffices for decline. A fixed prior can behave differently even at the same baseline.
* At fixed baseline, the largest positive gain compatible with a specified minimum loss at a later pressure is attained by three policies. The longest alternating value sequence across distinct proxy levels determines the maximum number of turns. These bounds are proved in the text.
* Four policies permit two turns even under strict positivity of the ordered two-by-two minors and an increasing log score. Lean verifies the hypotheses and derivative signs in the positive variable x.
* Rank-one affine readouts force truth invariance and flat care to coincide under emotion interventions. In the contaminated retraining model the exact uniform refresh floor is g/(1+g).
* Hall inequalities on bearer-wise intersections characterize deterministic public assignments. Worst fiber deficiency prices common spares, fractional cover prices zero-query risk, and the three-class inquiry model has exact failure rates of 2ε/3, ε/(1+ε), and ε for shared, private-decoder, and deterministic protocols.

## Formal statements

* [DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence](../../formal/ddf-lean/DDF/FrontierDiscovery/GeneralGoodhartMonotonicityAndLumpableEmergence.lean)
* [DDF.FrontierDiscovery.FourPolicyTurns](../../formal/ddf-lean/DDF/FrontierDiscovery/FourPolicyTurns.lean)
* [DDF.FrontierDiscovery.SleeperTriggerHardeningAndLatentRoleFactorization](../../formal/ddf-lean/DDF/FrontierDiscovery/SleeperTriggerHardeningAndLatentRoleFactorization.lean)
* [DDF.UnifiedReality.MindBioAndFormation.ShiftedPacBayesGoodhartAndClinicalShift](../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/ShiftedPacBayesGoodhartAndClinicalShift.lean)
* [DDF.UnifiedReality.MindBioAndFormation.GaussianDPTradeoffAndOversightWalls](../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/GaussianDPTradeoffAndOversightWalls.lean)
* [DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor](../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/FeedbackTrapsAndObjectiveAnchor.lean)
* [DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress](../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/RecognitionAndRobustBearerRedress.lean)
* [DDF.UnifiedReality.JusticeAndInstitutions.HallCoverInquiryAndMinimax](../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/HallCoverInquiryAndMinimax.lean)
* [DDF.UnifiedReality.JusticeAndInstitutions.UnifiedCrossHingeMinimaxJusticeAndHumility](../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/UnifiedCrossHingeMinimaxJusticeAndHumility.lean)
* [DDF.UnifiedReality.JusticeAndInstitutions.ExecutionBridgeTraditionQuotientAndRestrictedJustice](../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/ExecutionBridgeTraditionQuotientAndRestrictedJustice.lean)
