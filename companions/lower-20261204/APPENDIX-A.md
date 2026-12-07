# Appendix A coverage for the published December 4 lower-bound paper

The checked input is the 594,762-byte `lower.pdf` from `optimal-diffusions/papers`, Git blob
`813b3752808eeb1008a57ae1848cbc8f3c1c33c6`, SHA-256
`8555e963cf14671e1512b0f3be5801c58c4eb853ce488985a7d3e9c7cdc72b6f`.
This is the posted 31-page document. Its substantive Appendix A is on numbered pp. 27–29.

| Posted text | Lean endpoint and correspondence |
| --- | --- |
| A.1, Gaussian posterior differentiation (A.1) and compact-support bound | `DiffusionLower.hasFDerivAt_physicalMean` and `hasFDerivAt_exactPhysicalScore` are the covariance and score identities. `Published20261204.appendix_A1_exact_spatial` packages their (t^{-1}+C\delta d/t^2) bound for a prior in the physical support ball. The proof uses a valid universal coefficient 4 on the support term; it does not assert the preliminary optimal coefficient 1 in (A.2). |
| Lemma A.1, hidden and reference scores for Constructions 3.3/4.3 | `Published20261204.appendix_A1_sparse_spatial`, `appendix_A1_dense_spatial` are the actual cutoff-and-dilation formulas and hold for every `t > 0`, not just `t ≥ δ`. The codebook sizes, mixture weight and likelihood cutoff do not occur in the bound. `Dense.Revised.referenceInput_mem_revisedBothScoresClass` and the two families' regular class lemmas supply the literal simultaneous cap at `t ≥ δ`. The reference posterior spectral bound itself is `Cloud.Revised.covariance_le_posterior`. |
| Lemma A.2, reference score at (t\geq T) | `Published20261204.appendix_A2_reference_risk` and `appendix_A2_reference_spatial` give both quantities for the same `anchor`, `blendTime` and moved atom of Construction 5.3. The risk is integrated against the moved-atom law, not the reference law. The reference Lipschitz constant has exactly the printed form (1/t+C\beta\ell^2/d). |
| A.2, (5.2) and (5.3) for the common oracle | `Published20261204.appendix_A2_common_risk` and `appendix_A2_common_spatial` use the actual common smooth field with its reconstruction / blend / fixed-reference phases. The squared score error is normalized by (t); the norm estimate holds on the entire open positive variance range. |
| Proposition A.3, including (A.3) | `Published20261204.published_proposition_A_3` reuses `RevisedPadding.revised_proposition_A_3` with the positive-query model and either fixed KL direction, `esc > 0`, the same simultaneous score cap for risk, stopping and cost, and the exponential remainder in `massTerm`. The further inverse-polynomial corollary is `RevisedPadding.ambient_main_either_kl` (Theorem 1.1). Its intrinsic reduction is reused from `RevisedPadding.intrinsic_query_both_kl`. |

All names in the table are under `DiffusionLower`. The previous December 2 manuscript uses (A.4) for the posted (A.3), and (5.5)/(5.6) for the posted (5.2)/(5.3). The estimates themselves did not change in these passages. The December 3 expanded manuscript's B.1–B.3 and separate preprocessing proofs are not substituted for this pinned public Appendix A.

## Preprocessing scope

The introduction and §2 of the public paper count every score evaluation, including preprocessing. The existing `Model.Algorithm` transcript starts at step zero and `Algorithm.queryCount_eq_haltTime` charges each step before termination; `Model.PositiveQueries.positiveCountOn` takes the worst expected charge over the same input class and allows every positive variance. There is no separate preprocessed side-information or free-pilot oracle in the posted paper, and no public Remark 3.8 or equations (A.17)–(A.20). The older two-phase and small-smoothing preprocessing files remain in their own December 3 revision.
