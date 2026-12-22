import DiffusionLower.Revision20261203.AmbientGaussianScore
import DiffusionLower.Revision20261203.AmbientLogisticLaw
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual Gaussian-smoothed logistic kernel of Theorem 4.4.
Its score derivative lies in [-1/t,0], with the upper bound proved
by conditional variance and integration by parts for the true posterior. -/

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

namespace DiffusionLower.Revision20261203

noncomputable def ambientLogisticGaussian (s t x : ℝ) : ℝ :=
  (sqrt (2*Real.pi*t))⁻¹*ambientGaussianZ (ambientLogisticLaw s) t x

theorem ambient_logistic_gaussian_mass {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (ambientLogisticGaussian s t) ∧ (∫ x, ambientLogisticGaussian s t x)=1 := by
  let μ := ambientLogisticLaw s
  let _ : IsProbabilityMeasure μ := ambient_logistic_probability hs
  let G := fun p : ℝ × ℝ => gaussianPDFReal p.2 (t.toNNReal) p.1
  have hEq (x : ℝ) : ambientLogisticGaussian s t x = ∫ y, G (x,y) ∂μ := by
    unfold ambientLogisticGaussian ambientGaussianZ ambientGaussianMoment
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      simp only [G,ambientGaussianWeight,one_mul,gaussianPDFReal,coe_toNNReal _ ht.le])
  have hG : Measurable G := by unfold G; fun_prop
  have hv : t.toNNReal ≠ 0 := (toNNReal_pos.mpr ht).ne'
  have hi (y : ℝ) : Integrable (fun x => G (x,y)) := integrable_gaussianPDFReal _ _
  have hMass (y : ℝ) : (∫ x, ‖G (x,y)‖) = 1 := by
    have he (x : ℝ) : ‖G (x,y)‖ = G (x,y) :=
      Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)
    simp_rw [he]
    exact integral_gaussianPDFReal_eq_one _ hv
  have hProd : Integrable G ((volume : Measure ℝ).prod μ) :=
    (integrable_prod_iff' hG.aestronglyMeasurable).2
      ⟨Eventually.of_forall hi, (integrable_const (1:ℝ)).congr
        (Eventually.of_forall fun y => (hMass y).symm)⟩
  constructor
  · rw [show ambientLogisticGaussian s t = fun x => ∫ y, G (x,y) ∂μ from funext hEq]
    exact hProd.integral_prod_left
  · simp_rw [hEq]
    rw [integral_integral_swap hProd]
    have hI : (fun y => ∫ x, G (x,y)) = fun _ => (1:ℝ) :=
      funext (fun y => integral_gaussianPDFReal_eq_one _ hv)
    rw [hI]
    simp

theorem ambient_logistic_gaussian_score_slopes {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x : ℝ) :
    let μ := ambientLogisticLaw s
    let a := ambientGaussianScore μ t
    let ap := ambientGaussianVar μ t x/t^2-1/t
    HasDerivAt a ap x ∧ -(1/t) ≤ ap ∧ ap ≤ 0 := by
  let μ := ambientLogisticLaw s
  let _ : IsProbabilityMeasure μ := ambient_logistic_probability hs
  let Z := ambientGaussianZ μ t x
  let W := ambientGaussianWeight t x
  let m := ambientGaussianMean μ t x
  let a := ambientLogisticScore s
  let q := fun y => ambientLogistic s y*W y/Z
  have hZ : 0 < Z := ambient_gaussian_normalizer_pos μ ht x
  have hq (y : ℝ) : 0 ≤ q y :=
    div_nonneg (mul_nonneg (ambient_logistic_pos hs y).le
      (ambient_gaussian_weight_bound ht x y).1.le) hZ.le
  have hMom := ambient_logistic_L1_L2 hs
  have hI0 : Integrable W μ := by
    simpa only [one_mul] using ambient_gaussian_weighted_integrable ht (integrable_const (1:ℝ)) x
  have hI1 : Integrable (fun y => y*W y) μ := ambient_gaussian_weighted_integrable ht hMom.1 x
  have hI2 : Integrable (fun y => y^2*W y) μ := ambient_gaussian_weighted_integrable ht hMom.2 x
  have hT0 : Integrable (fun y => ambientLogistic s y*W y) :=
    (ambient_logistic_integrable_iff hs W).1 hI0
  have hT1 : Integrable (fun y => y*(ambientLogistic s y*W y)) := by
    have H := (ambient_logistic_integrable_iff hs (fun y => y*W y)).1 hI1
    apply H.congr
    exact Eventually.of_forall (fun y => by ring)
  have hT2 : Integrable (fun y => y^2*(ambientLogistic s y*W y)) := by
    have H := (ambient_logistic_integrable_iff hs (fun y => y^2*W y)).1 hI2
    apply H.congr
    exact Eventually.of_forall (fun y => by ring)
  have hP : Integrable q := hT0.div_const _
  have hMass : (∫ y, q y)=1 := by
    unfold q
    rw [integral_div, ← ambient_logistic_integral hs]
    have hZint : (∫ y, W y ∂μ) = Z := by
      simp only [Z,W,ambientGaussianZ,ambientGaussianMoment,one_mul]
    rw [hZint]
    exact div_self hZ.ne'
  have hI1' : Integrable (fun y => y*q y) := by
    apply (hT1.div_const Z).congr
    exact Eventually.of_forall (fun y => by unfold q; ring)
  have hMeanAbs : (∫ y, y*q y) = m := by
    have he : (fun y => y*q y) = fun y => ambientLogistic s y*(y*W y)/Z :=
      funext (fun y => by unfold q; ring)
    rw [he, integral_div, ← ambient_logistic_integral hs]
    rfl
  have hM : Integrable (fun y => (y-m)*q y) := by
    apply (hI1'.sub (hP.const_mul m)).congr
    exact Eventually.of_forall (fun y => by simp only [Pi.sub_apply]; ring)
  have hMean : (∫ y, (y-m)*q y)=0 := by
    simp_rw [sub_mul]
    rw [integral_sub hI1' (hP.const_mul _), integral_const_mul, hMass, hMeanAbs, mul_one, sub_self]
  have hV : Integrable (fun y => (y-m)^2*q y) := by
    have H := ((hT2.div_const Z).add (hI1'.const_mul (-2*m))).add (hP.const_mul (m^2))
    apply H.congr
    exact Eventually.of_forall (fun y => by simp only [Pi.add_apply]; unfold q; ring)
  have hA : Integrable (fun y => (y-m)*a y*q y) := by
    apply (hM.norm.const_mul (1/s)).mono
    · have hcA : Continuous a := continuous_iff_continuousAt.2 (fun y =>
        (ambient_logistic_score_derivative hs y).continuousAt)
      have hqC : Continuous q := ((ambient_logistic_continuous hs).mul
        (by unfold W ambientGaussianWeight; fun_prop)).div_const _
      exact (((continuous_id.sub continuous_const).mul hcA).mul hqC).aestronglyMeasurable
    · apply Eventually.of_forall
      intro y
      change ‖(y-m)*a y*q y‖ ≤ ‖(1/s)*‖(y-m)*q y‖‖
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1/s),
        norm_norm, norm_mul]
      have hB : ‖a y‖ ≤ 1/s := (ambient_logistic_score_bounds hs y).1
      calc
        _ ≤ (‖y-m‖*(1/s))*‖q y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  have ha : Antitone a := by
    change Antitone (ambientLogisticScore s)
    apply antitone_of_deriv_nonpos
    · exact fun y => (ambient_logistic_score_derivative hs y).differentiableAt
    · intro y
      rw [(ambient_logistic_score_derivative hs y).deriv]
      exact (ambient_logistic_score_bounds hs y).2.2
  have hWD (y : ℝ) : HasDerivAt W ((x-y)/t*W y) y := by
    apply (((((hasDerivAt_const y x).sub (hasDerivAt_id y)).pow 2).neg.div_const
      (2*t)).exp).congr_deriv
    simp only [Nat.cast_ofNat, show 2-1=(1:ℕ) by decide, pow_one, zero_sub]
    change exp (-(x-y)^2/(2*t)) * (-(2*(x-y)*(-1))/(2*t)) = _
    unfold W ambientGaussianWeight
    field_simp [ht.ne']
  have hD (y : ℝ) : HasDerivAt q (q y*((x-y)/t+a y)) y := by
    apply (((ambient_logistic_derivative hs y).mul (hWD y)).div_const Z).congr_deriv
    unfold q a
    ring
  have hw (y : ℝ) : 0 ≤ W y ∧ W y ≤ 1 := by
    have H := ambient_gaussian_weight_bound ht x y
    exact ⟨H.1.le,H.2⟩
  have hTop : Tendsto (fun y => (y-m)*q y) atTop (𝓝 0) :=
    ambient_logistic_affine_boundary hs hZ hw tendsto_abs_atTop_atTop
  have hBot : Tendsto (fun y => (y-m)*q y) atBot (𝓝 0) :=
    ambient_logistic_affine_boundary hs hZ hw tendsto_abs_atBot_atTop
  have hVup := ambient_posterior_variance_le_noise ht hq hP hMass hM hMean hV hA ha hD hBot hTop
  have hVar : (∫ y, (y-m)^2*q y) = ambientGaussianVar μ t x := by
    have he : (fun y => (y-m)^2*q y) = fun y =>
        ambientLogistic s y*((y-m)^2*(W y/Z)) := funext (fun y => by unfold q; ring)
    rw [he, ← ambient_logistic_integral hs]
    exact ambient_gaussian_conditional_variance μ ht hMom.1 hMom.2 x
  rw [hVar] at hVup
  have hVlo := ambient_gaussian_variance_nonnegative μ ht hMom.1 hMom.2 x
  have ht2 : 0 < t^2 := by positivity
  refine ⟨ambient_gaussian_score_hasDerivAt μ ht hMom.1 hMom.2 x, ?_, ?_⟩
  · have H := div_nonneg hVlo ht2.le
    linarith
  · have hUp := div_le_div_of_nonneg_right hVup ht2.le
    have he : t/t^2=1/t := by field_simp [ht.ne']
    rw [he] at hUp
    linarith

end DiffusionLower.Revision20261203
