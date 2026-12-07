import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith

/-!
# Square roots of Radon–Nikodym densities

Reusable density helpers on arbitrary measurable spaces. These declarations do
not define a probability distance or assert a manuscript theorem.

The square-root density with respect to a measure represents the absolutely
continuous part. Recovering the mass of the whole measure explicitly requires
absolute continuity; none is needed for the finite-measure integrability lemmas.
-/

open MeasureTheory
open scoped ENNReal

namespace SqrtDiffusion.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Square root of the real-valued Radon–Nikodym density. -/
noncomputable def sqrtDensity (μ ν : Measure Ω) (x : Ω) : ℝ :=
  Real.sqrt ((μ.rnDeriv ν x).toReal)

@[fun_prop]
theorem measurable_sqrtDensity (μ ν : Measure Ω) :
    Measurable (sqrtDensity μ ν) := by
  unfold sqrtDensity
  exact (Measure.measurable_rnDeriv μ ν).ennreal_toReal.sqrt

theorem sqrtDensity_nonneg (μ ν : Measure Ω) (x : Ω) :
    0 ≤ sqrtDensity μ ν x :=
  Real.sqrt_nonneg _

@[simp]
theorem sqrtDensity_sq (μ ν : Measure Ω) (x : Ω) :
    sqrtDensity μ ν x ^ 2 = (μ.rnDeriv ν x).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

/-- Finite mass gives an L² square-root density, even without domination. -/
theorem memLp_sqrtDensity (μ ν : Measure Ω) [IsFiniteMeasure μ] :
    MemLp (sqrtDensity μ ν) 2 ν := by
  apply (memLp_two_iff_integrable_sq
    (measurable_sqrtDensity μ ν).aestronglyMeasurable).2
  simpa only [sqrtDensity_sq, IntegrableOn, Measure.restrict_univ] using
    (Measure.integrableOn_toReal_rnDeriv (ν := ν) (measure_ne_top μ Set.univ))

theorem integrable_sq_sub_sqrtDensity (μ ν ρ : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (sqrtDensity μ ρ x - sqrtDensity ν ρ x) ^ 2) ρ :=
  ((memLp_sqrtDensity μ ρ).sub (memLp_sqrtDensity ν ρ)).integrable_sq

theorem integrable_sq_add_sqrtDensity (μ ν ρ : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (sqrtDensity μ ρ x + sqrtDensity ν ρ x) ^ 2) ρ :=
  ((memLp_sqrtDensity μ ρ).add (memLp_sqrtDensity ν ρ)).integrable_sq

theorem sqrtDensity_sub_mul_add (μ ν ρ : Measure Ω) (x : Ω) :
    (sqrtDensity μ ρ x - sqrtDensity ν ρ x) *
        (sqrtDensity μ ρ x + sqrtDensity ν ρ x) =
      (μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal := by
  nlinarith [sqrtDensity_sq μ ρ x, sqrtDensity_sq ν ρ x]

theorem sq_sub_sqrtDensity_le (μ ν ρ : Measure Ω) (x : Ω) :
    (sqrtDensity μ ρ x - sqrtDensity ν ρ x) ^ 2 ≤
      (μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal := by
  have hprod := mul_nonneg (sqrtDensity_nonneg μ ρ x) (sqrtDensity_nonneg ν ρ x)
  nlinarith [sqrtDensity_sq μ ρ x, sqrtDensity_sq ν ρ x]

theorem sq_add_sqrtDensity_le (μ ν ρ : Measure Ω) (x : Ω) :
    (sqrtDensity μ ρ x + sqrtDensity ν ρ x) ^ 2 ≤
      2 * ((μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal) := by
  nlinarith [sqrtDensity_sq μ ρ x, sqrtDensity_sq ν ρ x,
    sq_nonneg (sqrtDensity μ ρ x - sqrtDensity ν ρ x)]

/-- Domination is explicit: without it the integral only sees the AC part. -/
theorem integral_sq_sqrtDensity (μ ν : Measure Ω) [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) :
    (∫ x, sqrtDensity μ ν x ^ 2 ∂ν) = μ.real Set.univ := by
  simp only [sqrtDensity_sq]
  exact Measure.integral_toReal_rnDeriv hμν

/-- Density change in an arbitrary sigma-finite common ambient measure. -/
theorem sqrtDensity_mul_sqrtDensity_ae (μ ν ρ : Measure Ω)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] (hμν : μ ≪ ν) :
    (fun x ↦ sqrtDensity μ ν x * sqrtDensity ν ρ x) =ᵐ[ρ] sqrtDensity μ ρ := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := ρ) hμν] with x hx
  change μ.rnDeriv ν x * ν.rnDeriv ρ x = μ.rnDeriv ρ x at hx
  unfold sqrtDensity
  rw [← Real.sqrt_mul ENNReal.toReal_nonneg, ← ENNReal.toReal_mul, hx]

/-- Nonnegativity needs no probability or finiteness assumption. -/
theorem integral_sq_sub_sqrtDensity_nonneg (μ ν ρ : Measure Ω) :
    0 ≤ ∫ x, (sqrtDensity μ ρ x - sqrtDensity ν ρ x) ^ 2 ∂ρ :=
  integral_nonneg fun x ↦ sq_nonneg (sqrtDensity μ ρ x - sqrtDensity ν ρ x)

/-- Finite dominated measures give the natural total-mass bound. -/
theorem integral_sq_sub_sqrtDensity_le (μ ν ρ : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ]
    (hμρ : μ ≪ ρ) (hνρ : ν ≪ ρ) :
    (∫ x, (sqrtDensity μ ρ x - sqrtDensity ν ρ x) ^ 2 ∂ρ) ≤
      μ.real Set.univ + ν.real Set.univ := by
  have hμ : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (ν := ρ) (measure_ne_top μ Set.univ))
  have hν : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal) ρ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (ν := ρ) (measure_ne_top ν Set.univ))
  calc
    (∫ x, (sqrtDensity μ ρ x - sqrtDensity ν ρ x) ^ 2 ∂ρ) ≤
        ∫ x, (μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal ∂ρ :=
      integral_mono (integrable_sq_sub_sqrtDensity μ ν ρ) (hμ.add hν)
        (sq_sub_sqrtDensity_le μ ν ρ)
    _ = μ.real Set.univ + ν.real Set.univ := by
      rw [integral_add hμ hν, Measure.integral_toReal_rnDeriv hμρ,
        Measure.integral_toReal_rnDeriv hνρ]

end SqrtDiffusion.Probability

