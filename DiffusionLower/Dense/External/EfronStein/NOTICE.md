# Apache-2.0 port from openai/math

Upstream repository: https://github.com/openai/math
Exact revision: `1581d4cbdd69a0faf34b2089614fe2a814316a6a`.
Upstream directory: `lean/OAI/Probability/LatticePassage/`.
License: Apache License, Version 2.0; the full upstream `lean/LICENSE` is
preserved as `LICENSE` in this directory. The three upstream source files
carry no separate copyright or attribution header. OpenAI is the repository
publisher; no new upstream author attribution is asserted.

Ported files: `ProductVariance.lean`, `FiniteVariance.lean`,
`BoundedEfronStein.lean`. Their proof bodies and statements are preserved.
Modifications on 2026-10-17: replace the upstream module import prefix with
`DiffusionLower.Dense.External.EfronStein`; replace the upstream namespace
`OAI.CompanionFPP` with `DiffusionLower.Dense.External.EfronStein`; add
prominent provenance/modification headers. No dependency pins are changed.

The source and this repository both use Lean v4.34.1 and Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The selected port does not include
`EfronStein.lean` (the unbounded truncation/Fatou extension), since the dense
loss is bounded. Its product-probability, measurability, and actual boundedness
premises must be discharged by consumers.

