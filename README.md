# Diffusion model sampling in Lean 4

This repository is the Lean 4 companion to two papers by Fan Chen, Sitan Chen,
Sinho Chewi, Jianfeng Lu, Liye Wang, and Matthew S. Zhang. It formalizes
score-query upper and lower bounds for diffusion model sampling.

| Manuscript (December 4, 2026) | Lean import | Theorem map |
| --- | --- | --- |
| [Settling the query complexity of diffusion model sampling](https://github.com/optimal-diffusions/papers/blob/d07dfc194dc97c8b612ce2862f5d20a66eeb96a0/upper.pdf) | `import UpperCompanion` | [Upper paper](companions/upper-20261204/README.md) |
| [Query lower bounds for diffusion model sampling with approximate scores](https://github.com/optimal-diffusions/papers/blob/d07dfc194dc97c8b612ce2862f5d20a66eeb96a0/lower.pdf) | `import LowerCompanion` | [Lower paper](companions/lower-20261204/README.md) |

## Main results

- **Upper paper:** Theorem 1.1 verifies the sampler’s Hellinger guarantee and
  score-query bound. Theorem 1.2 verifies the matching query lower bound and
  a separate total-variation impossibility result. Appendix L gives the
  upgrade to target-first KL.
- **Lower paper:** The formalization verifies the main KL query lower bound
  and necessary score accuracy, their intrinsic-dimension extensions, and
  the matching complexity regimes in Corollary 6.2.

The theorem maps link these results to their Lean declarations and state
the precise assumptions and conventions.

## Build

Install [Lean through Elan](https://lean-lang.org/install/manual/), with `lake`
on your PATH. Use Git to fetch dependencies, curl for the optional cache download,
and Python 3 for the verification script.
The checkout selects Lean 4.34.1 via [`lean-toolchain`](lean-toolchain)
and pins Mathlib and its dependencies in [`lake-manifest.json`](lake-manifest.json).
Use these pins for reproduction; do not run `lake update`.

```sh
git clone https://github.com/optimal-diffusions/lean.git
cd lean
lake exe cache get
lake --wfail build +UpperCompanion +LowerCompanion
```

`lake exe cache get` is an optional speedup: it downloads Mathlib's compiled
artifacts, not this repository’s proofs. If the cache is unavailable,
run the build command directly to compile the pinned dependencies from source.
Both companion libraries are also default targets of
`lake build`; the command above makes the targets explicit and treats build
warnings as errors. The build can take substantial time and disk space.

## Verify the named results

After building, run:

```sh
python3 scripts/check_companion.py --axioms
```

This checks source-file integrity against [`SHA256SUMS`](SHA256SUMS) and
runs the named Lean axiom audits. The only allowed axioms are `propext`,
`Classical.choice`, and `Quot.sound`. To check local copies of the pinned
manuscripts too, pass `--upper-pdf /path/to/upper.pdf` and
`--lower-pdf /path/to/lower.pdf`. The manifest is an integrity checklist,
not a signature.

## Cite and reuse

Please cite the corresponding manuscript above and the Git commit of this
repository that you used. The original Lean code is licensed under
[Apache 2.0](LICENSE). [License scope](LICENSE-SCOPE.md) and the
[upper](companions/upper-20261204/THIRD-PARTY.md) and
[lower](companions/lower-20261204/THIRD-PARTY.md) notices identify third-party
material. The manuscripts are linked, not redistributed here.
