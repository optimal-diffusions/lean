# Verify the combined manuscript companion

[arXiv:2612.31494v1](https://arxiv.org/abs/2612.31494v1) is the short main paper. The [full manuscript and appendices](https://github.com/optimal-diffusions/papers/blob/8a1994f0d7d3e2530ac690f661157e3fbf3b02f4/main_github.pdf) supply the exact statement inventory. The full PDF used for comparison has SHA-256 `f5941ed02a10d7b96baba1411565a8be245cb9cc79a6df918d680795113de979`; this is **not** the hash of the short arXiv PDF.

The [ledger](ledger.json) covers 78 manuscript blocks and 23 supplementary checks mapped to 1,720 Lean names. [Statement reviews](REVIEW.md) describe the scope. The historical isolated proof audit reported 7,647 strict Lake jobs and 53,068 declarations across 3,653 project modules, with only `propext`, `Classical.choice`, and `Quot.sound`. Those figures identify that audit, not a new run. The [historical proof-source manifest](FULL-SOURCES.sha256) records the audited input bytes. The [release file checksums](../../SHA256SUMS) cover the current public tree. A release-only comment redaction can change a source checksum without changing a proof; the historical manifest is not asserted to match those release copies.

From the repository root, after fetching the pinned dependencies (with the checkout and build cache on a persistent volume):

```sh
sha256sum -c SHA256SUMS
lake --wfail build
mkdir -p .lake/release-audit
python3 scripts/main_github_audit.py > .lake/release-audit/main-github-full.census
```

The prior audit checked the proof modules. The build command above also checks the two generated top-level import files. For complete statement verification, obtain the reviewed **full** `main_github.tex` from the authors, not the arXiv source or either PDF:

```sh
python3 scripts/check_main_github.py /path/to/main_github.tex \
  --census .lake/release-audit/main-github-full.census --require-complete
```

The checker requires TeX SHA-256 `1009d5845f7a91e5fe22839b5520d2f6d20225a3feb4c2cf5d69478942f50d94`. Without that file the Lean build and axiom census are still reproducible, but the complete manuscript-statement check cannot be rerun.

## Public export and historical checksums

The public snapshot retains the previously published comment text in these 12 otherwise identical Lean sources. The differences remove internal references or references to files not included in the public repository. No declarations or proof code changed in these substitutions.

- `SqrtDiffusion/Algorithm/V3ComparisonRun.lean`
- `SqrtDiffusion/Algorithm/V3SamplerChainDef.lean`
- `SqrtDiffusion/Posterior/TiltedHullControl.lean`
- `SqrtDiffusion/Posterior/TrajectoryNeighborhood/Defs.lean`
- `SqrtDiffusion/Posterior/TrajectoryNeighborhood/Single.lean`
- `SqrtDiffusion/Predictor/CoarseComplexIntegralLinear.lean`
- `SqrtDiffusion/Predictor/DirectOperatorBounds.lean`
- `SqrtDiffusion/Predictor/LobattoEllipse.lean`
- `SqrtDiffusion/Predictor/Retained/Bounds.lean`
- `SqrtDiffusion/Probability/Hellinger.lean`
- `SqrtDiffusion/Simulation/PhysicalTimeMixture.lean`
- `SqrtDiffusion/Simulation/PhysicalTimeNestedProgram.lean`

The checksums in `FULL-SOURCES.sha256` describe the earlier audit, not these public copies. Use the release `SHA256SUMS` for this checkout. The commands above generate a new Lean census from whichever source tree you build.
