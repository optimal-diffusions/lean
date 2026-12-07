import DiffusionLower.Cloud.BallDensityBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Inward dilation of actual conditioned Gaussian energy

Only energy on the original conditioning ball is used. The change of variables
keeps its actual Gaussian weight and normalizing constant.
-/

open MeasureTheory Metric InnerProductSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}

private theorem smul_mem_ball {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {x : Euc m} (hx : x ∈ closedBall (0 : Euc m) R) :
    a • x ∈ closedBall (0 : Euc m) R := by
  have hxR : ‖x‖ ≤ R := by simpa using hx
  simpa only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha] using (mul_le_of_le_one_left (norm_nonneg x) ha1).trans hxR

private theorem smul_ball_subset {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a • closedBall (0 : Euc m) R ⊆ closedBall (0 : Euc m) R := by
  rintro _ ⟨x, hx, rfl⟩
  exact smul_mem_ball ha ha1 hx

private theorem integrableOn_comp_smul_ball {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    {g : Euc m → ℝ} (hg : IntegrableOn g (closedBall (0 : Euc m) R) volume) :
    IntegrableOn (fun x => g (a • x)) (closedBall (0 : Euc m) R) volume := by
  have hi := ((integrable_indicator_iff measurableSet_closedBall).mpr hg).comp_smul ha.ne'
  apply hi.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  exact Set.indicator_of_mem (smul_mem_ball ha ha1 hx) g

/-- The exact exponent comparison, including the inward-dilation quadratic
term with its favorable sign. -/
theorem gaussPotential_dilation_sub_le {σ R a : ℝ} (hσ : 0 < σ)
    (ha : 0 < a) (ha1 : a ≤ 1) (c : Euc m) {y : Euc m}
    (hy : y ∈ closedBall (0 : Euc m) R) :
    gaussPotential c σ y - gaussPotential c σ (a⁻¹ • y) ≤
      (a⁻¹ - 1) * R * ‖c‖ / σ ^ 2 := by
  have hia : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha1
  have hyn : ‖y‖ ≤ R := by simpa using hy
  have hic : inner ℝ y c ≤ R * ‖c‖ :=
    (real_inner_le_norm y c).trans (mul_le_mul_of_nonneg_right hyn (norm_nonneg c))
  have ht : 0 ≤ a⁻¹ - 1 := by linarith
  have hlin := mul_le_mul_of_nonneg_left hic ht
  have hquad : (1 - (a⁻¹) ^ 2) * ‖y‖ ^ 2 ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith
  have heq : gaussPotential c σ y - gaussPotential c σ (a⁻¹ • y) =
      ((1 - (a⁻¹) ^ 2) * ‖y‖ ^ 2 + 2 * (a⁻¹ - 1) * inner ℝ y c) / (2 * σ ^ 2) := by
    unfold gaussPotential
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left]
    ring
  rw [heq]
  have hnum : (1 - (a⁻¹) ^ 2) * ‖y‖ ^ 2 + 2 * (a⁻¹ - 1) * inner ℝ y c ≤
      2 * (a⁻¹ - 1) * R * ‖c‖ := by nlinarith only [hlin, hquad]
  calc
    _ ≤ (2 * (a⁻¹ - 1) * R * ‖c‖) / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

private theorem gaussianWeight_dilation_le {σ R a : ℝ} (hσ : 0 < σ)
    (ha : 0 < a) (ha1 : a ≤ 1) (c : Euc m) {y : Euc m}
    (hy : y ∈ closedBall (0 : Euc m) R) :
    Real.exp (-gaussPotential c σ (a⁻¹ • y)) ≤
      Real.exp ((a⁻¹ - 1) * R * ‖c‖ / σ ^ 2) * Real.exp (-gaussPotential c σ y) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [gaussPotential_dilation_sub_le hσ ha ha1 c hy]

/-- Integrability of the actual rescaled gradient needs no derivative energy
outside the conditioning ball. -/
theorem integrable_dilated_gradient_ballCond {σ R a : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (ha : 0 < a) (ha1 : a ≤ 1) (c : Euc m) (f : Euc m → ℝ)
    (henergy : Integrable (fun y => ‖gradient f y‖ ^ 2) (ballCond c σ R)) :
    Integrable (fun x => ‖a • gradient f (a • x)‖ ^ 2) (ballCond c σ R) := by
  obtain ⟨C, hC, hlow⟩ := volume_ball_le_ballCond hσ hR c
  have hg : IntegrableOn (fun y => ‖gradient f y‖ ^ 2)
      (closedBall (0 : Euc m) R) volume := (henergy.smul_measure hC).mono_measure hlow
  have hcomp := integrableOn_comp_smul_ball ha ha1 hg
  have hind := (integrable_indicator_iff measurableSet_closedBall).mpr hcomp
  obtain ⟨C', hC', hupp⟩ := ballCond_le_volume hσ hR c
  have hi := (hind.smul_measure hC').mono_measure hupp
  have hres : Integrable (fun x => ‖gradient f (a • x)‖ ^ 2) (ballCond c σ R) := by
    apply hi.congr
    filter_upwards [ProbabilityTheory.ae_cond_mem measurableSet_closedBall] with x hx
    exact Set.indicator_of_mem hx _
  simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hres.const_mul (a ^ 2)

private theorem integrable_gaussian_weight_mul {ν : Measure (Euc m)}
    {g : Euc m → ℝ} (hg : Integrable g ν) (hgn : ∀ y, 0 ≤ g y)
    (c : Euc m) (σ b : ℝ) :
    Integrable (fun y => Real.exp (-gaussPotential c σ (b • y)) * g y) ν := by
  have hw : Measurable (fun y : Euc m => Real.exp (-gaussPotential c σ (b • y))) := by
    unfold gaussPotential
    fun_prop
  apply hg.mono' (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with y
  change ‖Real.exp (-gaussPotential c σ (b • y)) * g y‖ ≤ g y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hgn y))]
  apply mul_le_of_le_one_left (hgn y)
  apply Real.exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  unfold gaussPotential
  positivity

/-- Exact inward-dilation energy bound for the actual conditioned Gaussian.
The prefactor tends to one at `a=1`; no energy outside the ball, continuity of
the gradient, or differentiability premise is needed for this analytic step. -/
theorem ballCond_dilation_energy {σ R a : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (ha : 0 < a) (ha1 : a ≤ 1) (c : Euc m) (f : Euc m → ℝ)
    (henergy : Integrable (fun y => ‖gradient f y‖ ^ 2) (ballCond c σ R)) :
    Integrable (fun x => ‖a • gradient f (a • x)‖ ^ 2) (ballCond c σ R) ∧
      (∫ x, ‖a • gradient f (a • x)‖ ^ 2 ∂(ballCond c σ R)) ≤
        a ^ 2 * (a ^ m)⁻¹ * Real.exp ((a⁻¹ - 1) * R * ‖c‖ / σ ^ 2) *
          ∫ x, ‖gradient f x‖ ^ 2 ∂(ballCond c σ R) := by
  refine ⟨integrable_dilated_gradient_ballCond hσ hR ha ha1 c f henergy, ?_⟩
  let B := closedBall (0 : Euc m) R
  let G : Euc m → ℝ := fun y => ‖gradient f y‖ ^ 2
  let H : Euc m → ℝ := fun y => Real.exp (-gaussPotential c σ (a⁻¹ • y)) * G y
  let k := (a⁻¹ - 1) * R * ‖c‖ / σ ^ 2
  have hgn (y : Euc m) : 0 ≤ G y := sq_nonneg _
  have haB : MeasurableSet (a • B) := by
    change MeasurableSet (a • closedBall (0 : Euc m) R)
    rw [smul_closedBall' ha.ne']
    exact measurableSet_closedBall
  have hsub : a • B ⊆ B := smul_ball_subset ha ha1
  obtain ⟨C, hC, hlow⟩ := volume_ball_le_ballCond hσ hR c
  have hg : IntegrableOn G B volume := (henergy.smul_measure hC).mono_measure hlow
  have hweighted : IntegrableOn (fun y => Real.exp (-gaussPotential c σ y) * G y) B volume := by
    change Integrable (fun y => Real.exp (-gaussPotential c σ y) * G y) (volume.restrict B)
    simpa only [one_smul] using integrable_gaussian_weight_mul hg hgn c σ 1
  have hH : IntegrableOn H (a • B) volume :=
    integrable_gaussian_weight_mul (hg.mono_set hsub) hgn c σ a⁻¹
  have hHbound : (∫ y in a • B, H y) ≤
      Real.exp k * ∫ y in B, Real.exp (-gaussPotential c σ y) * G y := by
    calc
      _ ≤ ∫ y in a • B, Real.exp k * (Real.exp (-gaussPotential c σ y) * G y) := by
        apply integral_mono_ae hH ((hweighted.mono_set hsub).const_mul _)
        filter_upwards [ae_restrict_mem haB] with y hy
        have hw := mul_le_mul_of_nonneg_right
          (gaussianWeight_dilation_le hσ ha ha1 c (hsub hy)) (hgn y)
        simpa only [H, k, mul_assoc] using hw
      _ = Real.exp k * ∫ y in a • B, Real.exp (-gaussPotential c σ y) * G y :=
        integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hweighted
          (Filter.Eventually.of_forall fun y => mul_nonneg (Real.exp_nonneg _) (hgn y))
          (Filter.Eventually.of_forall hsub)) (Real.exp_nonneg _)
  have hdilate : (∫ x in B, Real.exp (-gaussPotential c σ x) * G (a • x)) =
      (a ^ m)⁻¹ * ∫ y in a • B, H y := by
    have heq (x : Euc m) : H (a • x) = Real.exp (-gaussPotential c σ x) * G (a • x) := by
      simp only [H, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [← show (fun x => H (a • x)) = (fun x => Real.exp (-gaussPotential c σ x) * G (a • x))
      from funext heq]
    simpa only [Euc, finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.setIntegral_comp_smul_of_pos (volume : Measure (Euc m)) H B ha
  have hleft : (∫ x, ‖a • gradient f (a • x)‖ ^ 2 ∂(ballCond c σ R)) =
      a ^ 2 * ((a ^ m)⁻¹ * ∫ y in a • B, H y) / ballWeight c σ R := by
    rw [integral_ballCond hσ hR]
    have heq : (fun x : Euc m => Real.exp (-gaussPotential c σ x) * ‖a • gradient f (a • x)‖ ^ 2) =
        (fun x => a ^ 2 * (Real.exp (-gaussPotential c σ x) * G (a • x))) := by
      funext x
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, G]
      ring
    rw [heq, integral_const_mul, hdilate]
  have hb := mul_le_mul_of_nonneg_left hHbound
    (mul_nonneg (sq_nonneg a) (inv_nonneg.mpr (pow_nonneg ha.le m)))
  have hh := div_le_div_of_nonneg_right hb (ballWeight_pos hσ hR c).le
  rw [hleft, integral_ballCond hσ hR]
  convert hh using 1 <;> ring

end
end DiffusionLower.Cloud
