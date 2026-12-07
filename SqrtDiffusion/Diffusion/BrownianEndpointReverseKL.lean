import SqrtDiffusion.Diffusion.BrownianEndpointTiltedMeasure
import SqrtDiffusion.Diffusion.BrownianEndpointItoMean
import SqrtDiffusion.Probability.RareMixture

/-! # Reverse KL of the actual bounded endpoint tilt

The first measure is the unchanged labelled Brownian law P and the second
is the actual terminal exponential tilt Q. Mutual absolute continuity
identifies log(dP/dQ) with minus the actual exponential exponent. Endpoint
L2 integrability, bounded energy and the proved original-law mean-zero
identity yield finite reverse KL, without any compensated Brownian-law
identification or forward-KL assertion.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory InformationTheory Set Brownian ProgressiveAverage
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- Reverse-orientation entropy of the actual terminal tilt: the original labelled
law is the first argument, and the constructed tilted law is the second argument.
The log-likelihood ratio is genuinely integrable before evaluating extended KL. -/
theorem brownianEndpointTiltedMeasure_reverse_kl
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ) :
    Integrable (llr (μ.prod (vectorPathLaw hab ι))
      (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda))
      (μ.prod (vectorPathLaw hab ι)) ∧
    klDiv (μ.prod (vectorPathLaw hab ι))
      (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) =
      ENNReal.ofReal (lambda ^ 2 / 2 * ∫ ω, brownianFieldEnergy (intervalZero Theta) ω
        ∂μ.prod (vectorPathLaw hab ι)) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let I := brownianEndpointIto hab μ Theta hTheta hK hbound
  let V := brownianFieldEnergy (intervalZero Theta)
  let Z := brownianEndpointExponential hab μ Theta hTheta hK hbound lambda
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hPQ : P ≪ Q := (brownianEndpointTiltedMeasure_equivalent hab μ Theta hTheta hK hbound lambda).2
  have hZ : Integrable Z P := (brownianEndpointExponential_normalization hab μ Theta hTheta hK hbound lambda).1
  have hI : Integrable I P := (Lp.memLp I).integrable (by norm_num)
  have hV : Integrable V P := integrable_brownianFieldEnergy hab μ (intervalZero Theta)
    (measurable_intervalZero Theta (measurable_process _ hab Theta hTheta)) K hK
    (fun u _ ω => intervalZero_norm_le Theta hK hbound u ω)
  have hr : (fun ω => Q.rnDeriv P ω) =ᵐ[P] fun ω => ENNReal.ofReal (Z ω) :=
    Measure.rnDeriv_withDensity₀ P hZ.aemeasurable.ennreal_ofReal
  have hl : llr P Q =ᵐ[P] fun ω => -(lambda * I ω - lambda ^ 2 / 2 * V ω) := by
    filter_upwards [SqrtDiffusion.Probability.llr_eq_neg_log_rnDeriv P Q hPQ, hr] with ω hlω hrω
    rw [hlω, hrω, ENNReal.toReal_ofReal (show 0 ≤ Z ω from (Real.exp_pos _).le)]
    exact congrArg Neg.neg (Real.log_exp _)
  have hi : Integrable (llr P Q) P :=
    (((hI.const_mul lambda).sub (hV.const_mul (lambda ^ 2 / 2))).neg).congr hl.symm
  refine ⟨hi, ?_⟩
  rw [klDiv_of_ac_of_integrable hPQ hi, integral_congr_ae hl,
    integral_neg, integral_sub (hI.const_mul lambda) (hV.const_mul (lambda ^ 2 / 2)),
    integral_const_mul, integral_const_mul]
  have hmean : (∫ ω, I ω ∂P) = 0 := integral_brownianEndpointIto hab μ Theta hTheta hK hbound
  simp only [hmean, mul_zero, zero_sub, neg_neg, probReal_univ, add_sub_cancel_right]
  rfl

end SqrtDiffusion.Diffusion
