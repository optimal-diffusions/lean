import DiffusionLower.Revision20261203.AmbientLogisticMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Uniform spatial curvature for convolution of the actual logistic
kernel with any probability law. This ensures the simultaneous spatial
regularity promise even when the uncapped log-uniform tail is very long. -/

open MeasureTheory Filter Real Set
open scoped Topology

namespace DiffusionLower.Revision20261203

noncomputable def ambientLogisticSlope (s x : ℝ) : ℝ :=
  -2*exp (-x/s)/(s^2*(1+exp (-x/s))^2)

noncomputable def ambientLogisticPrime (s x : ℝ) : ℝ :=
  ambientLogistic s x*ambientLogisticScore s x

noncomputable def ambientLogisticSecond (s x : ℝ) : ℝ :=
  ambientLogistic s x*((ambientLogisticScore s x)^2+ambientLogisticSlope s x)

noncomputable def ambientLogisticConvolution (s : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y, ambientLogistic s (x-y) ∂μ

theorem ambient_logistic_kernel_uniform {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < ambientLogistic s x ∧ ambientLogistic s x ≤ 1/s ∧
    |ambientLogisticPrime s x| ≤ ambientLogistic s x/s ∧
    |ambientLogisticSecond s x| ≤ (3/(2*s^2))*ambientLogistic s x := by
  have hK := ambient_logistic_pos hs x
  have hB := ambient_logistic_score_bounds hs x
  refine ⟨hK, ?_, ?_, ?_⟩
  · refine (ambient_logistic_exp_envelope hs x).trans ?_
    exact div_le_div_of_nonneg_right
      (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hs.le)) hs.le
  · unfold ambientLogisticPrime
    rw [abs_mul, abs_of_pos hK, div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hB.1 hK.le
  · unfold ambientLogisticSecond
    rw [abs_mul, abs_of_pos hK]
    have hS : |ambientLogisticSlope s x| ≤ 1/(2*s^2) := by
      unfold ambientLogisticSlope
      rw [abs_of_nonpos hB.2.2]
      linarith [hB.2.1]
    have hQ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hB.1
    rw [sq_abs] at hQ
    have he : (1/s)^2+1/(2*s^2)=3/(2*s^2) := by field_simp [hs.ne']; norm_num
    rw [mul_comm (3/(2*s^2))]
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact (abs_add_le _ _).trans (
      (add_le_add (by rw [abs_of_nonneg (sq_nonneg (ambientLogisticScore s x))]; exact hQ)
        hS).trans_eq he)

theorem ambient_logistic_prime_hasDerivAt {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (ambientLogisticPrime s) (ambientLogisticSecond s x) x := by
  apply ((ambient_logistic_derivative hs x).mul (ambient_logistic_score_derivative hs x)).congr_deriv
  unfold ambientLogisticSecond ambientLogisticSlope
  ring

private theorem ambient_convolution_deriv {f fp : ℝ → ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : ∀ x, HasDerivAt f (fp x) x) (hfpC : Continuous fp)
    {C D : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖fp x‖ ≤ D) (x : ℝ) :
    Integrable (fun y => fp (x-y)) μ ∧
    HasDerivAt (fun x => ∫ y, f (x-y) ∂μ) (∫ y, fp (x-y) ∂μ) x := by
  have hfC : Continuous f := continuous_iff_continuousAt.2 (fun x => (hf x).continuousAt)
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  have hf2 (z : ℝ) : Continuous (fun y => f (z-y)) :=
    hfC.comp (continuous_const.sub continuous_id)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (F := fun x y => f (x-y)) (F' := fun x y => fp (x-y))
    (bound := fun _ => D) univ_mem
  · exact Eventually.of_forall (fun z => (hf2 z).aestronglyMeasurable)
  · apply (integrable_const C).mono (hf2 x).aestronglyMeasurable
    exact Eventually.of_forall (fun y => by simpa only [Real.norm_of_nonneg hC0] using hC (x-y))
  · exact (hfpC.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall (fun y z _ => hD (z-y))
  · exact integrable_const D
  · apply Eventually.of_forall
    intro y z _
    rw [show (fun x => f (x-y)) = f ∘ (fun x => x-y) by rfl]
    have hz : HasDerivAt (fun x : ℝ => x-y) 1 z := (hasDerivAt_id z).sub_const y
    exact ((hf (z-y)).comp z hz).congr_deriv (mul_one _)

theorem ambient_logistic_convolution_score_lipschitz {s : ℝ} (hs : 0 < s)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    LipschitzWith (toNNReal (3/s^2))
      (fun x => deriv (fun y => log (ambientLogisticConvolution s μ y)) x) := by
  let K := ambientLogistic s
  let K' := ambientLogisticPrime s
  let K'' := ambientLogisticSecond s
  let k := ambientLogisticConvolution s μ
  let k' := fun x => ∫ y, K' (x-y) ∂μ
  let k'' := fun x => ∫ y, K'' (x-y) ∂μ
  have hC : Continuous K := continuous_iff_continuousAt.2
    (fun x => (ambient_logistic_derivative hs x).continuousAt)
  have hC' : Continuous K' := continuous_iff_continuousAt.2
    (fun x => (ambient_logistic_prime_hasDerivAt hs x).continuousAt)
  have hC'' : Continuous K'' := by
    have hS : Continuous (ambientLogisticScore s) := continuous_iff_continuousAt.2
      (fun x => (ambient_logistic_score_derivative hs x).continuousAt)
    have hL : Continuous (ambientLogisticSlope s) := by
      unfold ambientLogisticSlope
      apply Continuous.div (by fun_prop) (by fun_prop)
      exact fun _ => (by positivity : 0 < s^2*(1+exp (-_ / s))^2).ne'
    exact hC.mul ((hS.pow 2).add hL)
  have hK (x : ℝ) : ‖K x‖ ≤ 1/s := by
    rw [Real.norm_eq_abs, abs_of_pos (ambient_logistic_pos hs x)]
    exact (ambient_logistic_kernel_uniform hs x).2.1
  have hK' (x : ℝ) : ‖K' x‖ ≤ (1/s)/s :=
    ((ambient_logistic_kernel_uniform hs x).2.2.1).trans
      (div_le_div_of_nonneg_right (ambient_logistic_kernel_uniform hs x).2.1 hs.le)
  have hK'' (x : ℝ) : ‖K'' x‖ ≤ (3/(2*s^2))*(1/s) :=
    ((ambient_logistic_kernel_uniform hs x).2.2.2).trans
      (mul_le_mul_of_nonneg_left (ambient_logistic_kernel_uniform hs x).2.1 (by positivity))
  have hD (x : ℝ) := ambient_convolution_deriv μ (ambient_logistic_derivative hs) hC' hK hK' x
  have hD' (x : ℝ) := ambient_convolution_deriv μ (ambient_logistic_prime_hasDerivAt hs) hC'' hK' hK'' x
  have hkI (x : ℝ) : Integrable (fun y => K (x-y)) μ :=
    (integrable_const (1/s)).mono ((hC.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (fun y => by
        rw [Real.norm_of_nonneg (show 0 ≤ 1/s by positivity)]
        exact hK (x-y)))
  have hkPos (x : ℝ) : 0 < k x := by
    unfold k ambientLogisticConvolution
    rw [integral_pos_iff_support_of_nonneg (fun y => (ambient_logistic_pos hs (x-y)).le) (hkI x)]
    have he : Function.support (fun y => K (x-y)) = univ :=
      eq_univ_of_forall (fun y => (ambient_logistic_pos hs (x-y)).ne')
    rw [he,measure_univ]
    exact zero_lt_one
  have hLog (x : ℝ) : deriv (fun y => log (k y)) x = k' x/k x :=
    ((hD x).2.log (hkPos x).ne').deriv
  change LipschitzWith _ (fun x => deriv (fun y => log (k y)) x)
  rw [show (fun x => deriv (fun y => log (k y)) x) = fun x => k' x/k x from funext hLog]
  have hS (x : ℝ) : HasDerivAt (fun y => k' y/k y) ((k'' x*k x-k' x*k' x)/(k x)^2) x :=
    (hD' x).2.div (hD x).2 (hkPos x).ne'
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hS x).differentiableAt)
  intro x
  rw [(hS x).deriv]
  change ‖(k'' x*k x-k' x*k' x)/(k x)^2‖ ≤ ((toNNReal (3/s^2):ℝ))
  rw [coe_toNNReal _ (by positivity), Real.norm_eq_abs]
  have h1 : |k' x| ≤ k x/s := by
    rw [← Real.norm_eq_abs]
    change ‖∫ y, K' (x-y) ∂μ‖ ≤ _
    refine (norm_integral_le_integral_norm (fun y => K' (x-y))).trans ?_
    have H := integral_mono ((hD x).1.norm) ((hkI x).div_const s)
      (fun y => (ambient_logistic_kernel_uniform hs (x-y)).2.2.1)
    rwa [integral_div] at H
  have h2 : |k'' x| ≤ (3/(2*s^2))*k x := by
    rw [← Real.norm_eq_abs]
    change ‖∫ y, K'' (x-y) ∂μ‖ ≤ _
    refine (norm_integral_le_integral_norm (fun y => K'' (x-y))).trans ?_
    have H := integral_mono ((hD' x).1.norm) ((hkI x).const_mul (3/(2*s^2)))
      (fun y => (ambient_logistic_kernel_uniform hs (x-y)).2.2.2)
    rwa [integral_const_mul] at H
  have h3 : (k' x)^2 ≤ (k x/s)^2 :=
    (sq_abs (k' x)).symm ▸ (sq_le_sq₀ (abs_nonneg _) (div_pos (hkPos x) hs).le).2 h1
  rw [abs_div, abs_of_pos (sq_pos_of_pos (hkPos x))]
  apply (div_le_iff₀ (sq_pos_of_pos (hkPos x))).2
  have h4 := abs_sub (k'' x*k x) (k' x*k' x)
  rw [abs_mul (k'' x), abs_of_pos (hkPos x), ← pow_two (k' x),
    abs_of_nonneg (sq_nonneg (k' x))] at h4
  have h5 : |k'' x| * k x ≤ (3/(2*s^2))*(k x)^2 := by
    convert mul_le_mul_of_nonneg_right h2 (hkPos x).le using 1
    ring
  have he : (k x/s)^2 = (1/s^2)*(k x)^2 := by ring
  rw [he] at h3
  rw [← pow_two (k' x)]
  refine h4.trans ((add_le_add h5 h3).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have he' : 3/(2*s^2)+1/s^2 = 5/(2*s^2) := by field_simp [hs.ne']; norm_num
  rw [he']
  calc
    _ ≤ 6/(2*s^2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by field_simp [hs.ne']; norm_num

end DiffusionLower.Revision20261203
