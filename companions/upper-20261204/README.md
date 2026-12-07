# Settling the query complexity of diffusion model sampling

This companion is specific to the [December 4, 2026, upper-bound paper](https://github.com/optimal-diffusions/papers/blob/d07dfc194dc97c8b612ce2862f5d20a66eeb96a0/upper.pdf). It does not contain a second copy of the manuscript. The exact paper and dependency versions are recorded in [pin.json](pin.json).

## Theorem map

| Manuscript statement | Lean declaration | What is verified |
| --- | --- | --- |
| Theorem 1.1 | `SqrtDiffusion.Published20261204.published_theorem_1_1` | Hellinger accuracy, its total-variation consequence, the legal variance cutoff, and the deterministic number of score calls for the same run of Algorithm 6.2. The count also holds with arbitrary replies. |
| Theorem 1.2 | `DiffusionLower.Published20261204.published_upper_theorem_1_2` | The intrinsic and ambient query lower bounds at the printed Hellinger accuracy and inverse-polynomial score range, and a separate TV impossibility without a query budget. The Hellinger proof applies zero padding in the positive-query model; the TV proof uses the same full score field for separated targets. |
| Theorem L.1 | `SqrtDiffusion.Published20261204.published_theorem_L1_literal_uniform` | One sampler is chosen before the target and the supplied score. A coin drawn before any query selects the main or fallback branch. The result bounds target-first KL, admissible query times, and the expectation and upper tail of the actual number of calls. |
| Theorem L.2 | `SqrtDiffusion.Published20261204.exists_published_theorem_L2_literal` | The auxiliary rejection sampler uses the paper's geometric grid and runs to first acceptance. The theorem bounds target-first KL and the executed trace's ordinary expectation and tail. There is no deterministic rejection cap. |
| Lemma L.3 | `SqrtDiffusion.klDiv_rareMixture_le` | The KL inequality for the rare mixture, including when the main branch law is singular. |

Here *target-first* means KL(target ‖ output). Hellinger uses the paper's unhalved squared convention. Theorem 1.1 requires the stated heat-variance score risk; it does not replace it with a pointwise approximation assumption. The computational model counts exact-real score calls, not machine-level runtime.

## Reproduce

Follow the root [build instructions](../../README.md#build) and
[named verification](../../README.md#verify-the-named-results). Theorem 1.2's
TV obstruction is the two-Gaussian common-field example in
[the lower paper, §2, Eq. (2.10)](https://github.com/optimal-diffusions/papers/blob/d07dfc194dc97c8b612ce2862f5d20a66eeb96a0/lower.pdf).
See [third-party notices](THIRD-PARTY.md).
