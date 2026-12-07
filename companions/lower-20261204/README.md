# December 4 lower paper: §§1–6 source correspondence

The reference is the 31-page December 4 public `lower.pdf`, *Query lower
bounds for diffusion model sampling with approximate scores*. Git blob:
`813b3752808eeb1008a57ae1848cbc8f3c1c33c6`. SHA-256:
`8555e963cf14671e1512b0f3be5801c58c4eb853ce488985a7d3e9c7cdc72b6f`.

## Named statements

Import `DiffusionLower.Published20261204.Core`. The checked endpoint names
are in namespace `DiffusionLower.Published20261204`.

| Printed component | Endpoint and scope |
| --- | --- |
| Theorem 1.1, (1.1) | `published_theorem_1_1_absolute_lip`: an absolute Lipschitz cap is chosen before the inverse-polynomial exponent; `max(sqrt(d/log d), d*esc²/eps²)` under inverse-polynomial score tolerance. Holds in either KL direction, on the unrestricted admissible class or the same simultaneous score-regularity class on which the count, termination and risk are taken. |
| §2.1: oracle model | `PositiveQuery`, `Input`, `Algorithm.Active`/actual stop and `positiveCountOn` in the existing model. The field is fixed, all positive noise variances are legal, including those below the accuracy cutoff, and all evaluations (including any oracle preprocessing) are charged. No samples from the prior, density oracle, or support cover information are supplied. `admissiblePrior_ambient_iff` removes the trivial ambient cover promise. |
| §2.2–2.3 and Lemma 2.9 | Actual `Cloud.RevisedPosterior`, `Cloud.RevisedInformation`, `Cloud.RevisedDilation`, `Cloud.RevisedRecognition` and `Cloud.RevisedReference` modules. `published_lemma_2_9` gives the paid first-query floor using the actual exact-score point-mass witnesses from the chosen class; see also `revised_first_query_kl`. |
| Theorem 3.1 and Proposition 3.4 | `published_theorem_3_1`: literal uniformly hidden cloud size, conditioned-Gaussian product cloud and continuous score gate. Includes the full positive-score `max(1,sqrt(d/log(d/esc)))` estimate and the inverse-polynomial consequence. `strongClass_le_pointwise` specializes to the paper's pointwise class; taking the stronger class itself adds both-score Lipschitz regularity. The actual oracle agrees for every variance at most `δ/2`. |
| Theorem 4.1 and Proposition 4.4 | `published_theorem_4_1` and `published_theorem_4_1_both_scores`: actual independent dense codebook, weighted likelihood cutoff, smooth correction for admissibility, and `d*esc²/(eps²+C*exp(-c*d))` with its constant floor. Hellinger is the paper's unhalved squared distance. These are separate worst-case grounds for the maximum in Theorem 1.1. |
| Theorem 5.1 | `published_theorem_5_1` and `published_theorem_5_1_entire_score`: target-first KL and `esc² ≤ C*eps² / log(d/(sqrt δ*eps))`. The original jointly smooth common score and actual two-atom targets are used. The latter theorem allows an arbitrary probability-valued total rule of the entire score field. It does not require a black-box simulator or assume the true score is spatially Lipschitz. |
| Theorem 5.4 and its inverse budget bound | `published_theorem_5_4`, `published_theorem_5_4_budget`: no exponential remainder, with the approximate-score-only regularity class and score zero permitted. The square-root term is defined to be zero at score zero. The inverse bound uses the *actual* finite worst-case expected count. |
| Theorem 6.1 | `published_theorem_6_1` uses actual zero padding: ambient dimension in the feasibility log; supplied dimension in the query terms, and unchanged Gaussian score replies in padded coordinates. The both-score remainder and inverse-polynomial removal are independently available as `RevisedPadding.intrinsic_query_both_kl` and `RevisedPadding.intrinsic_query_both_kl_polynomial`. |
| Corollary 6.2 | `published_corollary_6_2` is the two-sided bound on the infimum of costs of actual measurable positive-query algorithms. It reuses the earlier checked algorithm witnesses. `RevisedPadding.matching_factor` is the scalar implication under min(d⋆, Lsc) ≤ L^A. The separate `CompanionMatch` endpoint checks the actual December 4 L.1/L.2 programs at the printed two-regime calibration, with measured ordinary trace expectation. The CountedSampler calibration is not represented as a new arbitrary-prefix lemma for the separate optimum model. |
| §6.3 | `published_section_6_3`: the actual given algorithm pays the robustness product and the score-tolerance floor. The sufficient range and matching assertion come from Corollary 6.2 and the same scalar comparison; the extreme-precision regime is not claimed solved. |

See also the [Appendix A statement map](APPENDIX-A.md) and [third-party notices](THIRD-PARTY.md).

For setup and the executable axiom audit, see the root [build](../../README.md#build)
and [verification](../../README.md#verify-the-named-results) instructions.
