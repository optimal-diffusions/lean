import SqrtDiffusion.Channel.IntrinsicDimension
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# The smoothed target and its exact score

Source: `main_lower.tex`, Section 2.1.

`smoothed π t` is `π_t = π * N(0, t I)`, the law of `X + √t G` for independent
`X ∼ π` and a standard Gaussian `G`.  `smoothedDensity π t` is its Lebesgue
density, written as the convolution of `π` with the Gaussian kernel, and
`exactScore π t` is `s⋆_t = ∇ log π_t`, written as `(∇π_t)/π_t`.

A query asks for the field at a noise variance and a point, and receives the
full score vector: `Query d = ℝ × ℝ^d` and responses in `ℝ^d`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DiffusionLower

/-- The ambient space `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A score evaluation asks for the field at a noise variance and a point. -/
abbrev Query (d : ℕ) := ℝ × Euc d

/-- A score field, `ŝ t x`. -/
abbrev Field (d : ℕ) := ℝ → Euc d → Euc d

/-- Read a field as a function on queries, as the algorithm sees it. -/
def Field.onQueries {d : ℕ} (s : Field d) : Query d → Euc d := fun q => s q.1 q.2

variable {d : ℕ}

/-- The density of `N(0, t I)` on `ℝ^d`. -/
noncomputable def gaussianKernel (d : ℕ) (t : ℝ) (z : Euc d) : ℝ :=
  (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * t))

/-- `π_t = π * N(0, t I)`, the law of `X + √t G`. -/
noncomputable def smoothed (π : Measure (Euc d)) (t : ℝ) : Measure (Euc d) :=
  (π.prod (stdGaussian (Euc d))).map fun p => p.1 + Real.sqrt t • p.2

/-- The Lebesgue density of `π_t`, as a convolution. -/
noncomputable def smoothedDensity (π : Measure (Euc d)) (t : ℝ) (x : Euc d) : ℝ :=
  ∫ y, gaussianKernel d t (x - y) ∂π

/-- The exact score `s⋆_t = ∇ log π_t`, written as `(∇π_t)/π_t`. -/
noncomputable def exactScore (π : Measure (Euc d)) (t : ℝ) (x : Euc d) : Euc d :=
  (smoothedDensity π t x)⁻¹ • gradient (smoothedDensity π t) x

theorem smoothed_dirac (x₀ : Euc d) (t : ℝ) :
    smoothed (Measure.dirac x₀) t
      = (stdGaussian (Euc d)).map fun g => x₀ + Real.sqrt t • g := by
  rw [smoothed, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem isProbabilityMeasure_smoothed (π : Measure (Euc d)) [IsProbabilityMeasure π] (t : ℝ) :
    IsProbabilityMeasure (smoothed π t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

end DiffusionLower
