/-
Ported from https://github.com/openai/math, revision
1581d4cbdd69a0faf34b2089614fe2a814316a6a,
file `lean/OAI/Analysis/KLS/Regularization/RegularPotential.lean`.

Copyright OpenAI.  Licensed under the Apache License, Version 2.0; see
`DiffusionLower/External/KLS/NOTICE.md` in this repository for the licence and
the full provenance record.

Changes made in this port, and only these, both confined to the import block:
* the module path `OAI.Analysis.KLS.*` became `DiffusionLower.External.KLS.*`,
  and the `import` lines were rewritten to match;
* upstream `Model.lean` used `import Mathlib`; it now names the modules it
  needs, and the four derivative modules that `import Mathlib` had been
  supplying transitively were added to `Spectral/BrascampLiebMoments.lean`
  where they are used.  This keeps the repository's focused Mathlib cache
  sufficient.
No statement, proof, declaration name or namespace was touched: the Lean and
Mathlib pins of `openai/math` at that revision are identical to this
repository's, and the upstream namespace `OAI.LeanBlast.KLS` is preserved.
-/
import DiffusionLower.External.KLS.Stein.SteinHessianDefs
import DiffusionLower.External.KLS.Measures.PotentialMeasure

namespace OAI

noncomputable section
open scoped ContDiff

namespace LeanBlast.KLS

structure IsRegularPotential {n : ℕ} (V : Space n → ℝ) (t t' : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ V
  lower_pos : 0 < t
  le_upper : t ≤ t'
  lower_bound : ∀ x v : Space n,
    t * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v
  upper_bound : ∀ x v : Space n,
    fderiv ℝ (fderiv ℝ V) x v v ≤ t' * ‖v‖ ^ 2

theorem IsRegularPotential.upper_pos {n : ℕ} {V : Space n → ℝ} {t t' : ℝ}
    (hV : IsRegularPotential V t t') : 0 < t' :=
  lt_of_lt_of_le hV.lower_pos hV.le_upper

theorem IsRegularPotential.hessian_nonneg {n : ℕ} {V : Space n → ℝ} {t t' : ℝ}
    (hV : IsRegularPotential V t t') (x v : Space n) :
    0 ≤ fderiv ℝ (fderiv ℝ V) x v v :=
  (mul_nonneg hV.lower_pos.le (sq_nonneg _)).trans (hV.lower_bound x v)

theorem IsRegularPotential.hessian_pos {n : ℕ} {V : Space n → ℝ} {t t' : ℝ}
    (hV : IsRegularPotential V t t') (x : Space n) {v : Space n} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ V) x v v :=
  (mul_pos hV.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hV.lower_bound x v)

end LeanBlast.KLS

end

end OAI
