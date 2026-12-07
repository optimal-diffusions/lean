import SqrtDiffusion.Posterior.WeightedAffineDifferentiation
import SqrtDiffusion.Posterior.WeightedCovarianceControl
import SqrtDiffusion.Posterior.EulerTiltExponent
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! # Quotient differentiation of genuinely integrable affine exponential families -/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- The actual normalized vector integral of a scalar affine exponential family. -/
def normalizedAffineMean (H D : Ω → ℂ) (V : Ω → E) (ζ : ℂ) : E :=
  (∫ x, Complex.exp (ζ*D x)*H x ∂μ)⁻¹ •
    ∫ x, Complex.exp (ζ*D x) • (H x • V x) ∂μ

omit [CompleteSpace E] in
/-- This ratio is literally the normalized density moment, including its actual partition. -/
theorem normalizedAffineMean_eq_integral (H D : Ω → ℂ) (V : Ω → E) (ζ : ℂ) :
    normalizedAffineMean μ H D V ζ =
      ∫ x, normalizedDensity μ (fun y => H y*Complex.exp (ζ*D y)) x • V x ∂μ := by
  have hpart : (∫ x,H x*Complex.exp (ζ*D x) ∂μ)=
      (∫ x,Complex.exp (ζ*D x)*H x ∂μ) := by
    congr 1
    funext x
    exact mul_comm _ _
  have he (x : Ω) : normalizedDensity μ (fun y => H y*Complex.exp (ζ*D y)) x • V x =
      (∫ y,Complex.exp (ζ*D y)*H y ∂μ)⁻¹ • (Complex.exp (ζ*D x) • (H x • V x)) := by
    unfold normalizedDensity partition
    rw [hpart]
    simp only [smul_smul,div_eq_mul_inv]
    congr 1
    ring
  simp_rw [he]
  rw [integral_smul]
  rfl

/-- The quotient derivative is derived from weighted dominated differentiation, not postulated. -/
theorem hasDerivAt_normalizedAffineMean_zero {H D : Ω → ℂ} {V : Ω → E} {Θ : Ω → ℝ}
    (hH : Measurable H) (hD : Measurable D) (hV : AEStronglyMeasurable V μ)
    (hΘ : ∀ x,0≤Θ x) {c K a : ℝ} (hc : 0<c) (hK : 0<K) (ha : 0≤a)
    (hDbound : ∀ x,‖D x‖≤K*(1+Θ x)) (hVbound : ∀ x,‖V x‖≤a*(1+Θ x))
    (hexp : Integrable (fun x => ‖H x‖*Real.exp (c*Θ x)) μ)
    (h1 : (∫ x,H x ∂μ)=1) :
    HasDerivAt (normalizedAffineMean μ H D V)
      ((∫ x,D x • (H x • V x) ∂μ) - (∫ x,D x*H x ∂μ) • (∫ x,H x • V x ∂μ)) 0 := by
  have hN := (hasDerivAt_weighted_affine_zero hH hD hV hΘ hc hK ha hDbound hVbound hexp).2
  have hZ := (hasDerivAt_weighted_affine_zero hH hD
    (V := fun _ => (1:ℂ)) aestronglyMeasurable_const hΘ hc hK (a := 1) (by norm_num)
    hDbound (fun x => by simpa using hΘ x) hexp).2
  simp only [smul_eq_mul,mul_one] at hZ
  have hZ0 : (∫ x,Complex.exp ((0:ℂ)*D x)*H x ∂μ)=1 := by
    simpa only [zero_mul,Complex.exp_zero,one_mul] using h1
  have hd := (hZ.inv (by rw [hZ0];exact one_ne_zero)).smul hN
  have hf : ((fun ζ : ℂ => ∫ x,Complex.exp (ζ*D x)*H x ∂μ)⁻¹ •
      (fun ζ : ℂ => ∫ x,Complex.exp (ζ*D x) • (H x • V x) ∂μ))=
      normalizedAffineMean μ H D V := rfl
  rw [hf] at hd
  simpa only [zero_mul,Complex.exp_zero,one_smul,one_mul,Pi.inv_apply,h1,
    inv_one,one_pow,div_one,neg_smul,sub_eq_add_neg,add_comm] using hd

end SqrtDiffusion.Posterior
