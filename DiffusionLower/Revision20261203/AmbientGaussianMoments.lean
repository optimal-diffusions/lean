import DiffusionLower.Revision20261203.AmbientPosteriorVariance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Actual derivative and conditional moment formulas for the
one-dimensional Gaussian convolution, not merely a formal score identity. -/

open MeasureTheory Filter Real Set
open scoped Topology

namespace DiffusionLower.Revision20261203

noncomputable def ambientGaussianWeight (t x y : ℝ) : ℝ :=
  exp (-(x-y)^2/(2*t))

noncomputable def ambientGaussianMoment (μ : Measure ℝ) (t : ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f y*ambientGaussianWeight t x y ∂μ

theorem ambient_gaussian_weight_bound {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 < ambientGaussianWeight t x y ∧ ambientGaussianWeight t x y ≤ 1 := by
  unfold ambientGaussianWeight
  exact ⟨exp_pos _,exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (sq_nonneg _)) (by positivity))⟩

theorem ambient_gaussian_weight_hasDerivAt {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun u => ambientGaussianWeight t u y)
      (-(x-y)/t*ambientGaussianWeight t x y) x := by
  apply (((((hasDerivAt_id x).sub_const y).pow 2).neg.div_const (2*t)).exp).congr_deriv
  simp only [id_eq, Nat.cast_ofNat, show 2-1=(1:ℕ) by decide, pow_one, mul_one]
  change exp (-(x-y)^2/(2*t)) * (-(2*(x-y))/(2*t)) = _
  unfold ambientGaussianWeight
  field_simp [ht.ne']

private theorem ambient_gaussian_deriv_bound {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    |-(x-y)/t*ambientGaussianWeight t x y| ≤ (1+2*t)/t := by
  let u := (x-y)^2/(2*t)
  have hu : 0 ≤ u := by unfold u; positivity
  let W := ambientGaussianWeight t x y
  have hW : 0 < W ∧ W ≤ 1 := ambient_gaussian_weight_bound ht x y
  have hE : u*W ≤ 1 := by
    have he : W = exp (-u) := by
      unfold W ambientGaussianWeight u
      rw [neg_div]
    rw [he]
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    linarith [add_one_le_exp u]
  have hTw : (x-y)^2*W ≤ 2*t := by
    have hA := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*t by positivity)
    have he : 2*t*(u*W)=(x-y)^2*W := by unfold u; field_simp [ht.ne']
    rw [he, mul_one] at hA
    exact hA
  have hAbs : |x-y| ≤ 1+(x-y)^2 := by
    nlinarith [sq_nonneg (|x-y|-1/2), sq_abs (x-y)]
  have H := mul_le_mul_of_nonneg_right hAbs hW.1.le
  have hP : |x-y| * W ≤ 1+2*t := by linarith
  rw [abs_mul, abs_div, abs_neg, abs_of_pos ht, abs_of_pos hW.1]
  calc
    _ = (|x-y| * W)/t := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hP ht.le

theorem ambient_gaussian_weighted_integrable {μ : Measure ℝ} {f : ℝ → ℝ}
    {t : ℝ} (ht : 0 < t) (hf : Integrable f μ) (x : ℝ) :
    Integrable (fun y => f y*ambientGaussianWeight t x y) μ := by
  apply hf.mono (hf.aestronglyMeasurable.mul (by unfold ambientGaussianWeight; fun_prop))
  apply Eventually.of_forall
  intro y
  have h := ambient_gaussian_weight_bound ht x y
  change ‖f y*ambientGaussianWeight t x y‖ ≤ ‖f y‖
  rw [norm_mul, Real.norm_of_nonneg h.1.le]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h.2 (norm_nonneg (f y))

theorem ambient_gaussian_moment_hasDerivAt {μ : Measure ℝ} {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : Integrable f μ) (hyf : Integrable (fun y => y*f y) μ) (x : ℝ) :
    HasDerivAt (ambientGaussianMoment μ t f)
      ((-x/t)*ambientGaussianMoment μ t f x +
        (1/t)*ambientGaussianMoment μ t (fun y => y*f y) x) x := by
  let W := ambientGaussianWeight t
  let F := fun z y => f y*W z y
  let F' := fun z y => f y*(-(z-y)/t*W z y)
  have hMeas (z : ℝ) : AEStronglyMeasurable (F z) μ :=
    (ambient_gaussian_weighted_integrable ht hf z).aestronglyMeasurable
  have hA (z : ℝ) : Continuous (fun y => -(z-y)/t*W z y) := by unfold W ambientGaussianWeight; fun_prop
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun y => ((1+2*t)/t)*‖f y‖)
    (univ_mem (f := 𝓝 x)) (Eventually.of_forall hMeas)
    (ambient_gaussian_weighted_integrable ht hf x)
    (hf.aestronglyMeasurable.mul (hA x).aestronglyMeasurable)
    (Eventually.of_forall fun y z _ => by
      unfold F'
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm ((1+2*t)/t) |f y|]
      exact mul_le_mul_of_nonneg_left (ambient_gaussian_deriv_bound ht z y) (abs_nonneg _))
    (hf.norm.const_mul _)
    (Eventually.of_forall fun y z _ => (ambient_gaussian_weight_hasDerivAt ht z y).const_mul (f y))
  apply hD.2.congr_deriv
  have hE : (∫ y, F' x y ∂μ) =
      ∫ y, (-x/t)*(f y*W x y)+(1/t)*((y*f y)*W x y) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by unfold F'; ring)
  rw [hE, integral_add ((ambient_gaussian_weighted_integrable ht hf x).const_mul _)
    ((ambient_gaussian_weighted_integrable ht hyf x).const_mul _), integral_const_mul,
    integral_const_mul]
  rfl

theorem ambient_gaussian_normalizer_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < ambientGaussianMoment μ t (fun _ => 1) x := by
  unfold ambientGaussianMoment
  simp only [one_mul]
  have hI := ambient_gaussian_weighted_integrable (μ := μ) ht
    (integrable_const (1:ℝ)) x
  simp only [one_mul] at hI
  rw [integral_pos_iff_support_of_nonneg (fun y => (ambient_gaussian_weight_bound ht x y).1.le) hI]
  have he : Function.support (ambientGaussianWeight t x) = univ :=
    eq_univ_of_forall (fun y => (ambient_gaussian_weight_bound ht x y).1.ne')
  rw [he, measure_univ]
  exact zero_lt_one

end DiffusionLower.Revision20261203
