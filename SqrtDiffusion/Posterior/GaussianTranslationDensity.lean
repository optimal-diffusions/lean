import SqrtDiffusion.Channel.GaussianDensity
import SqrtDiffusion.Posterior.GaussianKernel

/-! # Actual translated Gaussian measure and its likelihood density

The Gaussian density is reused from the frozen channel module. Translation
and completion of the norm square give the actual density under stdGaussian.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-- Translating the actual standard Gaussian is its exponential likelihood tilt. -/
theorem map_add_stdGaussian_eq_withDensity (h : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun g => h + g) =
      (stdGaussian (EuclideanSpace ℝ ι)).withDensity
        (fun g => ENNReal.ofReal (gaussianExponential 1 g h)) := by
  rw [SqrtDiffusion.Channel.stdGaussian_eq_withDensity]
  change ((volume : Measure (EuclideanSpace ℝ ι)).withDensity _).map (MeasurableEquiv.addLeft h) = _
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)).map (MeasurableEquiv.addLeft h) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self h
  rw [SqrtDiffusion.Channel.map_withDensity_equiv _ _ _ (by fun_prop), hvol,
    ← withDensity_mul _ (by fun_prop) (by unfold gaussianExponential; fun_prop)]
  congr 1
  funext g
  change ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι *
    Real.exp (-‖-h + g‖ ^ 2 / 2)) =
    ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι *
      Real.exp (-‖g‖ ^ 2 / 2)) * ENNReal.ofReal (gaussianExponential 1 g h)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold gaussianExponential
  simp only [one_mul, one_pow]
  rw [mul_assoc, ← Real.exp_add]
  congr 1
  have hnorm : ‖-h + g‖ ^ 2 = ‖g‖ ^ 2 - 2 * ⟪h, g⟫ + ‖h‖ ^ 2 := by
    have heq : -h + g = g - h := by abel
    rw [heq, norm_sub_sq_real, real_inner_comm g h]
  rw [hnorm]
  ring_nf

/-- The shifted Gaussian is absolutely continuous with respect to its base law. -/
theorem map_add_stdGaussian_absolutelyContinuous (h : EuclideanSpace ℝ ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun g => h + g) ≪ stdGaussian (EuclideanSpace ℝ ι) := by
  rw [map_add_stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

end SqrtDiffusion.Posterior
