import SqrtDiffusion.Diffusion.BrownianLabelledMarginal
import SqrtDiffusion.Algorithm.Execution.CorrectorDriftProgressive
import SqrtDiffusion.Algorithm.Execution.CorrectorGaussianReference

/-! # Actual corrector's original-reference joint labelled marginal
No tilted-law or simulator-law identification is asserted here.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set Diffusion Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (h eta : ℝ) (heta : 0 < eta) (hh : 0 ≤ h)
variable (μ : Measure H) [IsProbabilityMeasure μ]

/-- Full original label/value law at every transformed time, including zero. -/
theorem correctorBrownianBaseline_joint_law (t : Icc 0 (correctorClock eta h)) :
    (μ.prod (vectorPathLaw (correctorClock_nonneg heta hh) ι)).map
      (fun w => (w.1, correctorBrownianBaseline h eta t w)) =
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (fun q => (q.1, Real.sqrt (2 * eta * t.val) • q.2)) := by
  have he : Real.sqrt (2 * eta) * Real.sqrt (t.val - 0) = Real.sqrt (2 * eta * t.val) := by
    rw [sub_zero, Real.sqrt_mul (by positivity : 0 ≤ 2 * eta)]
  simpa only [correctorBrownianBaseline, he] using
    labelled_scaled_brownianValue_law (ι := ι) (correctorClock_nonneg heta hh) μ t (Real.sqrt (2 * eta))

/-- The clock precision is exact, including tau=0. -/
theorem correctorBrownianBaseline_clock_joint_law (tau : ℝ) (htau : 0 ≤ tau) (htauh : tau ≤ h) :
    (μ.prod (vectorPathLaw (correctorClock_nonneg heta hh) ι)).map
      (fun w => (w.1, correctorBrownianBaseline h eta
        ⟨correctorClock eta tau, correctorClock_nonneg heta htau,
          (correctorClock_strictMono heta).monotone htauh⟩ w)) =
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (fun q => (q.1, Real.sqrt (correctorReferencePrecision eta tau) • q.2)) := by
  have he : 2 * eta * correctorClock eta tau = correctorReferencePrecision eta tau := by
    unfold correctorClock correctorReferencePrecision
    field_simp
  simpa only [he] using correctorBrownianBaseline_joint_law h eta heta hh μ
    ⟨correctorClock eta tau, correctorClock_nonneg heta htau,
      (correctorClock_strictMono heta).monotone htauh⟩

/-- Nonnegative Gaussian conditional moments yield actual reference integrability.
All labels are retained, and each Gaussian section is genuinely integrable. -/
theorem correctorBrownianBaseline_integral_le (t : Icc 0 (correctorClock eta h)) (C : ℝ)
    (Phi : H × EuclideanSpace ℝ ι → ℝ) (hPhi : Measurable Phi)
    (hPhi0 : ∀ q, 0 ≤ Phi q)
    (hsections : ∀ᵐ label ∂μ, Integrable (fun g : EuclideanSpace ℝ ι =>
      Phi (label, Real.sqrt (2 * eta * t.val) • g)) (stdGaussian (EuclideanSpace ℝ ι)))
    (hbound : ∀ᵐ label ∂μ, (∫ g : EuclideanSpace ℝ ι,
      Phi (label, Real.sqrt (2 * eta * t.val) • g) ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ C) :
    Integrable (fun w => Phi (w.1, correctorBrownianBaseline h eta t w))
      (μ.prod (vectorPathLaw (correctorClock_nonneg heta hh) ι)) ∧
    (∫ w, Phi (w.1, correctorBrownianBaseline h eta t w)
      ∂μ.prod (vectorPathLaw (correctorClock_nonneg heta hh) ι)) ≤ C := by
  have he : Real.sqrt (2 * eta) * Real.sqrt (t.val - 0) = Real.sqrt (2 * eta * t.val) := by
    rw [sub_zero, Real.sqrt_mul (by positivity : 0 ≤ 2 * eta)]
  have hs : ∀ᵐ label ∂μ, Integrable (fun g : EuclideanSpace ℝ ι =>
      Phi (label, (Real.sqrt (2 * eta) * Real.sqrt (t.val - 0)) • g))
        (stdGaussian (EuclideanSpace ℝ ι)) := by simpa only [he] using hsections
  have hb : ∀ᵐ label ∂μ, (∫ g : EuclideanSpace ℝ ι,
      Phi (label, (Real.sqrt (2 * eta) * Real.sqrt (t.val - 0)) • g)
        ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ C := by simpa only [he] using hbound
  exact labelled_scaled_brownianValue_integral_le (correctorClock_nonneg heta hh)
    μ t (Real.sqrt (2 * eta)) C Phi hPhi hPhi0 hs hb

end SqrtDiffusion.Algorithm.Execution
