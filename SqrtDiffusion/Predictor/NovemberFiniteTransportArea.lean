import SqrtDiffusion.Channel.GaussianDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-! The Gaussian area step for the signed finite-iterate maps.
It only needs an injective map and pointwise relative derivatives on the
retained set, not an extension that is globally injective or differentiable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def transportGaussianDensity (x : E) : ℝ :=
  ((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι * Real.exp (-‖x‖ ^ 2 / 2)

theorem transportGaussianDensity_pos (x : E) : 0 < transportGaussianDensity x := by
  unfold transportGaussianDensity
  positivity

theorem lintegral_transportGaussianDensity :
    (∫⁻ x : E, ENNReal.ofReal (transportGaussianDensity x)) = 1 := by
  have h := withDensity_apply (μ := (volume : Measure E))
    (fun x => ENNReal.ofReal (transportGaussianDensity x)) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  rw [← h]
  unfold transportGaussianDensity
  rw [← Channel.stdGaussian_eq_withDensity ι]
  exact measure_univ

/-- The actual Gaussian-density times absolute Jacobian integral is at most
one, with no normalization of the retained set. -/
theorem gaussian_area_le_one (R : Set E) (hR : MeasurableSet R)
    (T : E → E) (J : E → E →L[ℝ] E)
    (hJ : ∀ x ∈ R, HasFDerivWithinAt T (J x) R x) (hT : InjOn T R) :
    (∫⁻ x in R, ENNReal.ofReal |(J x).det| *
      ENNReal.ofReal (transportGaussianDensity (T x))) ≤ 1 := by
  rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hR hJ hT
    (fun x => ENNReal.ofReal (transportGaussianDensity x))]
  exact (setLIntegral_le_lintegral _ _).trans_eq lintegral_transportGaussianDensity

/-- Density ratio in the Gaussian area argument, for the actual shift by
the vector `v`. The normalization factor cancels exactly. -/
theorem transportGaussianDensity_sub_smul_ratio (x v : E) (a : ℝ) :
    transportGaussianDensity (x-a • v) / transportGaussianDensity x =
      Real.exp (a * ⟪x,v⟫ - a^2 * ‖v‖^2 / 2) := by
  unfold transportGaussianDensity
  rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
  congr 1
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  ring


/-- Exact density-ratio cancellation for a signed map. The subsequent
determinant remainder estimate is the only place that needs smallness. -/
theorem signedGaussianTransport_identity (x v : E) (a div correction det : ℝ)
    (hd : 0 < det) :
    Real.exp (a * (⟪x,v⟫ - div + correction)) =
      (transportGaussianDensity (x-a • v) / transportGaussianDensity x) * det *
        Real.exp (a*correction + a^2*‖v‖^2/2 - a*div - Real.log det) := by
  rw [transportGaussianDensity_sub_smul_ratio, ← Real.exp_log hd, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_exp]
  ring


/-- The unnormalized area ratio under the actual joint law of prior signal
and observation. In particular the retained set is not conditioned upon.
The only joint Borel input is the Jacobian-weighted numerator. -/
theorem gaussian_joint_area_le_one
    (prior : Measure E) [IsProbabilityMeasure prior] (signalScale : ℝ)
    (R : Set E) (hR : MeasurableSet R) (T : E → E → E) (J : E → E → E →L[ℝ] E)
    (hJ : ∀ y x, x ∈ R → HasFDerivWithinAt (T y) (J y x) R x)
    (hT : ∀ y, InjOn (T y) R)
    (hm : Measurable (fun q : E × E => ENNReal.ofReal |(J q.1 q.2).det| *
      ENNReal.ofReal (transportGaussianDensity (T q.1 q.2)))) :
    (∫⁻ q in Prod.snd ⁻¹' R, (ENNReal.ofReal |(J q.1 q.2).det| *
      ENNReal.ofReal (transportGaussianDensity (T q.1 q.2))) /
      ENNReal.ofReal (transportGaussianDensity (q.2-signalScale • q.1))
      ∂(prior.prod (stdGaussian E)).map (fun q => (q.1,signalScale • q.1+q.2))) ≤ 1 := by
  let D (q : E × E) := ENNReal.ofReal (transportGaussianDensity (q.2-signalScale • q.1))
  let A (q : E × E) := ENNReal.ofReal |(J q.1 q.2).det| *
    ENNReal.ofReal (transportGaussianDensity (T q.1 q.2))
  let S : Set (E × E) := Prod.snd ⁻¹' R
  change (∫⁻ q in S, A q / D q ∂_) ≤ _
  have hd : Measurable D := by unfold D transportGaussianDensity; fun_prop
  have hs : MeasurableSet S := measurable_snd hR
  have hm' : Measurable (S.indicator A) := hm.indicator hs
  have hmass : ∀ᵐ q ∂prior.prod (volume : Measure E), D q < ∞ :=
    Filter.Eventually.of_forall fun q => ENNReal.ofReal_lt_top
  rw [Channel.signal_joint_eq_withDensity]
  change (∫⁻ q in S, A q / D q ∂(prior.prod (volume : Measure E)).withDensity D) ≤ _
  rw [← lintegral_indicator hs, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd hmass]
  have he : D * S.indicator (fun q => A q / D q) = S.indicator A := by
    funext q
    by_cases hq : q ∈ S
    · simp only [Pi.mul_apply, indicator_of_mem hq]
      exact ENNReal.mul_div_cancel
        (ENNReal.ofReal_pos.mpr (transportGaussianDensity_pos _)).ne' ENNReal.ofReal_ne_top
    · simp [indicator_of_notMem hq]
  rw [he, lintegral_prod _ hm'.aemeasurable]
  calc
    _ ≤ ∫⁻ _ : E, (1 : ℝ≥0∞) ∂prior := by
      apply lintegral_mono
      intro y
      change (∫⁻ x, S.indicator A (y,x)) ≤ 1
      have hg : (fun x : E => S.indicator A (y,x)) =
          R.indicator (fun x => ENNReal.ofReal |(J y x).det| *
            ENNReal.ofReal (transportGaussianDensity (T y x))) := by
        funext x
        by_cases hx : x ∈ R <;> simp [S,A,hx]
      rw [hg, lintegral_indicator hR]
      exact gaussian_area_le_one R hR (T y) (J y) (hJ y) (hT y)
    _ = _ := by simp

end SqrtDiffusion.Predictor.NovemberCausal
