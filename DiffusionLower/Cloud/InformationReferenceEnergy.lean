import DiffusionLower.Cloud.InformationContent
import DiffusionLower.Cloud.Posterior
import DiffusionLower.Dense.PosteriorGeometry
import Mathlib.Probability.Moments.Tilted

/-! # The reference quadratic energy under the actual posterior tilt -/

open MeasureTheory ProbabilityTheory Metric Set Filter InnerProductSpace
open OAI.LeanBlast.KLS
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}

theorem integrable_continuous_ballCond {σ R : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (c : Euc m) {f : Euc m → ℝ} (hf : Continuous f) :
    Integrable f (ballCond c σ R) := by
  let := isProbabilityMeasure_ballCond hσ hR c
  obtain ⟨B, hB⟩ := exists_ae_bound_continuous_ballCond c σ R hf
  exact Integrable.of_mem_Icc (-B) B hf.measurable.aemeasurable hB

def referenceEnergy (y : Euc m) : ℝ := ‖y‖ ^ 2 / 2

theorem contDiff_referenceEnergy : ContDiff ℝ ∞ (referenceEnergy (m := m)) :=
  (contDiff_norm_sq ℝ).div_const 2

def energyTiltDenominator (σ θ : ℝ) : ℝ := 1 - θ * σ ^ 2
def energyTiltCenter (c : Euc m) (σ θ : ℝ) : Euc m :=
  (energyTiltDenominator σ θ)⁻¹ • c
def energyTiltScale (σ θ : ℝ) : ℝ := σ / Real.sqrt (energyTiltDenominator σ θ)
def energyTiltConstant (c : Euc m) (σ θ : ℝ) : ℝ :=
  θ * ‖c‖ ^ 2 / (2 * energyTiltDenominator σ θ)

theorem energyTiltScale_pos {σ θ : ℝ} (hσ : 0 < σ)
    (hδ : 0 < energyTiltDenominator σ θ) : 0 < energyTiltScale σ θ :=
  div_pos hσ (Real.sqrt_pos.mpr hδ)

theorem energyTiltScale_sq {σ θ : ℝ} (hδ : 0 < energyTiltDenominator σ θ) :
    energyTiltScale σ θ ^ 2 = σ ^ 2 / energyTiltDenominator σ θ := by
  rw [energyTiltScale, div_pow, Real.sq_sqrt hδ.le]

theorem referenceEnergy_tilt_square {σ θ : ℝ} (hσ : 0 < σ)
    (hδ : 0 < energyTiltDenominator σ θ) (c y : Euc m) :
    -gaussPotential c σ y + θ * referenceEnergy y = energyTiltConstant c σ θ -
      gaussPotential (energyTiltCenter c σ θ) (energyTiltScale σ θ) y := by
  rw [gaussPotential, gaussPotential, energyTiltScale_sq hδ]
  simp only [energyTiltCenter, referenceEnergy, energyTiltConstant,
    norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hδ)]
  field_simp [hδ.ne', hσ.ne']
  dsimp [energyTiltDenominator]
  ring

theorem referenceEnergy_tilt_weight {σ θ : ℝ} (hσ : 0 < σ)
    (hδ : 0 < energyTiltDenominator σ θ) (c y : Euc m) :
    Real.exp (-gaussPotential c σ y) * Real.exp (θ * referenceEnergy y) =
      Real.exp (energyTiltConstant c σ θ) *
        Real.exp (-gaussPotential (energyTiltCenter c σ θ) (energyTiltScale σ θ) y) := by
  rw [← Real.exp_add, referenceEnergy_tilt_square hσ hδ, sub_eq_add_neg, Real.exp_add]

private theorem setIntegral_exp_referenceEnergy_ballCond {σ R θ : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) (hδ : 0 < energyTiltDenominator σ θ)
    (c : Euc m) {s : Set (Euc m)} (hs : MeasurableSet s) :
    (∫ y in s, Real.exp (θ * referenceEnergy y) ∂ballCond c σ R) =
      Real.exp (energyTiltConstant c σ θ) *
        (∫ y in closedBall (0 : Euc m) R ∩ s,
          Real.exp (-gaussPotential (energyTiltCenter c σ θ) (energyTiltScale σ θ) y)) /
          ballWeight c σ R := by
  rw [← integral_indicator hs, integral_ballCond hσ hR]
  congr 1
  rw [← integral_indicator measurableSet_closedBall, ← integral_const_mul,
    ← integral_indicator (measurableSet_closedBall.inter hs)]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    by_cases hy : y ∈ closedBall (0 : Euc m) R <;> by_cases hys : y ∈ s
    · simp only [indicator_of_mem hy, indicator_of_mem hys,
        indicator_of_mem (show y ∈ closedBall (0 : Euc m) R ∩ s from ⟨hy, hys⟩)]
      exact referenceEnergy_tilt_weight hσ hδ c y
    · simp [hy, hys]
    · simp [hy, hys]
    · simp [hy, hys]

/-- Completing the square gives equality of the actual normalized tilted laws. -/
theorem tilted_ballCond_referenceEnergy {σ R θ : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (hδ : 0 < energyTiltDenominator σ θ) (c : Euc m) :
    (ballCond c σ R).tilted (fun y => θ * referenceEnergy y) =
      ballCond (energyTiltCenter c σ θ) (energyTiltScale σ θ) R := by
  let := isProbabilityMeasure_ballCond hσ hR c
  have hσ' := energyTiltScale_pos hσ hδ
  have hW := ballWeight_pos hσ hR c
  have hW' := ballWeight_pos hσ' hR (energyTiltCenter c σ θ)
  have hC := Real.exp_pos (energyTiltConstant c σ θ)
  have hd : (∫ y, Real.exp (θ * referenceEnergy y) ∂ballCond c σ R) =
      Real.exp (energyTiltConstant c σ θ) *
        ballWeight (energyTiltCenter c σ θ) (energyTiltScale σ θ) R / ballWeight c σ R := by
    simpa only [setIntegral_univ, inter_univ, ballWeight] using
      setIntegral_exp_referenceEnergy_ballCond hσ hR hδ c MeasurableSet.univ
  apply Measure.ext
  intro s hs
  rw [tilted_apply_eq_ofReal_integral _ s, integral_div,
    setIntegral_exp_referenceEnergy_ballCond hσ hR hδ c hs, hd,
    ballCond_apply hσ' hR _ hs]
  congr 1
  field_simp

theorem gradient_referenceEnergy (y : Euc m) : gradient referenceEnergy y = y := by
  have heq : (referenceEnergy (m := m)) = gaussPotential (0 : Euc m) 1 := by
    funext z
    simp [referenceEnergy, gaussPotential, div_eq_mul_inv, mul_comm]
  have hd := hasFDerivAt_gaussPotential (by norm_num : (1 : ℝ) ≠ 0) (0 : Euc m) y
  have hg : HasGradientAt referenceEnergy y y := by
    rw [hasGradientAt_iff_hasFDerivAt, heq]
    convert hd using 1
    simp only [one_pow, inv_one, sub_zero, one_smul]
    rfl
  exact hg.gradient

/-- The quadratic reference energy has variance bounded by its actual compact support. -/
theorem variance_referenceEnergy_ballCond {σ R : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (c : Euc m) :
    ProbabilityTheory.variance referenceEnergy (ballCond c σ R) ≤ σ ^ 2 * R ^ 2 := by
  let := isProbabilityMeasure_ballCond hσ hR c
  have hae : ∀ᵐ y ∂ballCond c σ R, y ∈ closedBall (0 : Euc m) R :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  have hb : ∀ᵐ y ∂ballCond c σ R, ‖y‖ ^ 2 ∈ Icc (0 : ℝ) (R ^ 2) := by
    filter_upwards [hae] with y hy
    simp only [mem_closedBall, dist_zero_right] at hy
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hy 2⟩
  have hint : Integrable (fun y : Euc m => ‖y‖ ^ 2) (ballCond c σ R) :=
    Integrable.of_mem_Icc 0 (R ^ 2) (by fun_prop) hb
  have hbint : (∫ y, ‖y‖ ^ 2 ∂ballCond c σ R) ≤ R ^ 2 := by
    calc
      _ ≤ ∫ _y, R ^ 2 ∂ballCond c σ R :=
        integral_mono_ae hint (integrable_const _) (hb.mono fun _ h => h.2)
      _ = _ := by simp
  have hp := Dense.mathlib_variance_le_ballCond_smooth hσ hR c contDiff_referenceEnergy
  simp only [gradient_referenceEnergy] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left hbint (sq_nonneg _))

theorem energyTiltDenominator_half_le {σ θ : ℝ} (_hσ : 0 < σ) (hσ1 : σ ^ 2 ≤ 1)
    (hθ : |θ| ≤ 1/2) : (1 : ℝ)/2 ≤ energyTiltDenominator σ θ := by
  have ht := (abs_le.mp hθ).2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg _
  have hprod : θ * σ ^ 2 ≤ (1 : ℝ)/2 := by
    calc
      θ * σ ^ 2 ≤ (1/2) * σ ^ 2 := mul_le_mul_of_nonneg_right ht hs
      _ ≤ (1/2) * 1 := mul_le_mul_of_nonneg_left hσ1 (by norm_num)
      _ = 1/2 := by ring
  dsimp [energyTiltDenominator]
  linarith

/-- Uniformly bounded tilted variance, including arbitrarily distant Gaussian centers. -/
theorem variance_tilted_referenceEnergy_le {σ R θ : ℝ} (hσ : 0 < σ)
    (hR : 0 < R) (hσ1 : σ ^ 2 ≤ 1) (hθ : |θ| ≤ 1/2) (c : Euc m) :
    ProbabilityTheory.variance referenceEnergy
      ((ballCond c σ R).tilted (fun y => θ * referenceEnergy y)) ≤ 2 * R ^ 2 := by
  have hhalf := energyTiltDenominator_half_le hσ hσ1 hθ
  have hδ : 0 < energyTiltDenominator σ θ := by linarith
  rw [tilted_ballCond_referenceEnergy hσ hR hδ]
  have hp := variance_referenceEnergy_ballCond (energyTiltScale_pos hσ hδ) hR
    (energyTiltCenter c σ θ)
  have hs : energyTiltScale σ θ ^ 2 ≤ 2 := by
    rw [energyTiltScale_sq hδ, div_le_iff₀ hδ]
    linarith
  exact hp.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))

end
end DiffusionLower.Cloud
