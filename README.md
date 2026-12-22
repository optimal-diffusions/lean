# Settling the query complexity of diffusion model sampling

Lean 4 companion to the paper by Fan Chen, Sitan Chen, Sinho Chewi, Jianfeng Lu, Liye Wang, and Matthew S. Zhang.

[Paper: arXiv:2612.31494v1](https://arxiv.org/abs/2612.31494v1) · [Full manuscript and appendices](https://github.com/optimal-diffusions/papers/blob/8a1994f0d7d3e2530ac690f661157e3fbf3b02f4/main_github.pdf) · [Verification guide](docs/main-github/README.md)

The arXiv paper gives the main results. Its appendix references point to the longer manuscript in the papers repository. The formalization uses the full manuscript's statements; the two PDFs are not interchangeable.

| Result | What is formalized | Lean source |
| --- | --- | --- |
| Theorem 1.1 | An executable sampler in the exact-real score-oracle model, with a deterministic score-query ceiling and Hellinger/total-variation accuracy. | [Upper bound](SqrtDiffusion/CurrentMatching/Final/SourceCorollary.lean) |
| Theorem 1.2(i) | A worst-case lower bound on the expected number of score queries. | [Query lower bound](DiffusionLower/CurrentManuscript/PublicLower.lean) |
| Theorem 1.2(ii) | A lower bound on the score accuracy needed to sample in total variation. | [Necessary score accuracy](DiffusionLower/CurrentManuscript/TailWholeField.lean) |
| Full manuscript, Theorem L.1 | Target-first KL and query guarantees for the rare-fallback sampler. This is a separate implementation from the primary program in Theorem 1.1. | [Appendix L](SqrtDiffusion/Published20261204/AppendixLLiteralUniform.lean) |

The claims concern the oracle model, not floating-point code. The [statement ledger](docs/main-github/ledger.json) records the correspondence with the full manuscript rather than certifying every sentence of either PDF.

## Build

Install [Elan](https://lean-lang.org/install/manual/). From the repository root run:

```sh
xargs lake exe cache get < scripts/mathlib-cache-roots.txt   # optional Mathlib cache
lake --wfail build
```

The top-level imports are `SqrtDiffusion` and `DiffusionLower`. Use the locked Lean 4.34.1 and Mathlib revisions; do not run `lake update`. [Verification and statement checks](docs/main-github/README.md) documents how to reproduce the axiom census and check the statement ledger. Neither the build nor the axiom census needs the TeX file; the statement-ledger check does.

The original companion code is licensed under [Apache 2.0](LICENSE). See [license scope](LICENSE-SCOPE.md) and [third-party attributions](THIRD-PARTY.md). The manuscript is distributed separately. To cite the formalization, give its Git commit along with the [paper version](https://arxiv.org/abs/2612.31494v1).
