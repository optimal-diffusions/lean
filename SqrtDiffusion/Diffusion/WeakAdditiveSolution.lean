import SqrtDiffusion.Diffusion.FilteredBrownianPath

/-! A genuine additive-noise weak-solution predicate on an arbitrary filtered
probability space. No stopped-law agreement, uniqueness, or comparison energy
is part of the definition. Continuous full-interval paths exclude explosion. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set
open Brownian

/-- An adapted continuous solution with an actual filtration-aware Brownian
driver and a common a.s. all-time integral equation. -/
structure IsWeakAdditiveSolution {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {h : ℝ} (hh : 0 ≤ h) (eta : ℝ) (x : EuclideanSpace ℝ ι)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω))
    (Q : Measure Ω) (B X : Ω → VectorPath 0 h ι) : Prop where
  brownian : IsFilteredBrownianPath hh F Q B
  measurable : Measurable X
  adapted : StronglyAdapted F (fun t omega => X omega t)
  drift_integrable : ∀ᵐ omega ∂Q,
    IntervalIntegrable (fun u => f u (forcingExtension hh (X omega) u)) volume 0 h
  equation : ∀ᵐ omega ∂Q, ∀ t : Icc 0 h,
    X omega t = x + Real.sqrt (2*eta) • B omega t +
      ∫ u in (0:ℝ)..(t:ℝ), f u (forcingExtension hh (X omega) u)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {h eta : ℝ} {hh : 0 ≤ h} {x : EuclideanSpace ℝ ι}
variable {f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}

/-- The initial condition follows from the equation and the actual Brownian
initial condition; it is not a further weak-solution hypothesis. -/
theorem IsWeakAdditiveSolution.initial (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    ∀ᵐ omega ∂Q, X omega ⟨0,le_rfl,hh⟩ = x := by
  filter_upwards [hsol.brownian.initial, hsol.equation] with omega hB hX
  have he := hX ⟨0,le_rfl,hh⟩
  simpa only [hB, smul_zero, intervalIntegral.integral_same, add_zero] using he

/-- The normalized coordinate path used to push an arbitrary weak solution to
canonical path space. It does not represent X as a function of its driver. -/
def normalizedWeakSolutionPath (eta : ℝ) (x : EuclideanSpace ℝ ι)
    (X : Ω → VectorPath 0 h ι) (omega : Ω) : VectorPath 0 h ι :=
  (Real.sqrt (2*eta))⁻¹ • (X omega - ContinuousMap.const (Icc 0 h) x)

/-- Normalization preserves ambient path measurability. -/
theorem IsWeakAdditiveSolution.measurable_normalizedPath
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    Measurable (normalizedWeakSolutionPath eta x X) := by
  exact (hsol.measurable.sub measurable_const).const_smul ((Real.sqrt (2*eta))⁻¹)

/-- Normalization preserves adaptedness to the actual solution filtration. -/
theorem IsWeakAdditiveSolution.adapted_normalizedPath
    (hsol : IsWeakAdditiveSolution hh eta x f F Q B X) :
    StronglyAdapted F (fun t omega => normalizedWeakSolutionPath eta x X omega t) := by
  intro t
  exact ((hsol.adapted t).sub stronglyMeasurable_const).const_smul ((Real.sqrt (2*eta))⁻¹)

end SqrtDiffusion.Diffusion
