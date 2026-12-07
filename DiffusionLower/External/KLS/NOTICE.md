# Ported code: Brascamp–Lieb from `openai/math`

The Lean files under `DiffusionLower/External/KLS/` are ported from the
**openai/math** repository.

* Upstream: <https://github.com/openai/math>
* Revision: `1581d4cbdd69a0faf34b2089614fe2a814316a6a` (2026-10-12)
* Upstream path: `lean/OAI/Analysis/KLS/`
* Licence: **Apache License, Version 2.0**
  (<https://www.apache.org/licenses/LICENSE-2.0>), the licence of the upstream
  repository. Copyright OpenAI.

## Why

`main_lower.tex` Lemma `lem:reference-posterior` uses the Brascamp–Lieb
variance inequality for the posterior of the conditioned Gaussian reference.
Neither the pinned Mathlib nor `SqrtDiffusion` has Brascamp–Lieb,
Prékopa–Leindler, or any log-concavity theory; `openai/math` is the only Lean source found, and that it pins **the same Lean
toolchain (`v4.34.1`) and the same Mathlib revision
(`d13f23b723b8a846827a245b89c10fc7d3f11612`)** as this repository, so the port
needs no forward-porting.

## Declarations used

The theorem this project consumes is

```
OAI.LeanBlast.KLS.brascamp_lieb :
  ContDiff ℝ ∞ V → Integrable (fun x => exp (-V x)) volume →
  (∀ x, (hessianMatrix V x).PosDef) → IsTestFunction h →
  variance (potentialMeasure V) h ≤ ∫ x, steinGamma V h h x ∂potentialMeasure V
```

in `Spectral/BrascampLieb.lean`, together with the definitions it is stated in
(`Model.lean`, `Measures/PotentialMeasure.lean`, `Stein/SteinHessianDefs.lean`,
`Sobolev/TestFunctions.lean`) and the files those depend on.

## Changes made

Only the import blocks were touched; every statement, proof, declaration name
and namespace is upstream's, and the upstream namespace `OAI.LeanBlast.KLS` is
preserved so that provenance stays visible at every use site.

1. `OAI.Analysis.KLS.*` module paths became `DiffusionLower.External.KLS.*`,
   with the `import` lines rewritten to match.
2. Upstream `Model.lean` used `import Mathlib`. It now names the nine Mathlib
   modules it needs, and the four derivative modules that `import Mathlib` had
   been supplying transitively (`Deriv.Inv`, `Deriv.Pow`,
   `SpecialFunctions.ExpDeriv`, `SpecialFunctions.Log.Deriv`) were added to
   `Spectral/BrascampLiebMoments.lean`, where they are used. This keeps this
   repository's focused Mathlib cache (`scripts/mathlib-cache-roots.txt`)
   sufficient; the Mathlib modules the port needs were added to that file.

## Verification performed here

* `lake --wfail build DiffusionLower.External.KLS.Spectral.BrascampLieb`
  succeeds against this repository's pins.
* No `sorry` anywhere under `DiffusionLower/External/`.
* `#print axioms OAI.LeanBlast.KLS.brascamp_lieb` reports only `propext`,
  `Classical.choice`, `Quot.sound`.

A build is not a statement audit. The *statement* above was read and is the
ordinary Brascamp–Lieb variance inequality for a smooth strongly log-concave
potential on all of `ℝⁿ`; it is stated for a potential that is positive
definite **everywhere**, so the convex-domain form that
`lem:reference-posterior` needs is a separate obligation of this project
(roadmap M3.4), not something the port supplies.

Upstream describes this repository as artifacts produced by an internal OpenAI
model, released at varying stages of verification. That provenance is the
reason for the checks above and for the separate statement review.
