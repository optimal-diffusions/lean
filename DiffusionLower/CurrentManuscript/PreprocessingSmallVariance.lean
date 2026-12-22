import DiffusionLower.CurrentManuscript.PreprocessingLowScore
import DiffusionLower.Revision20261203.PreprocessingLabeledAllVariance

/-! The Gaussian label error stays uniformly small as the variance decreases to zero. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203

theorem inverse_variance_exponential {b t : ℝ} (hb : 1 ≤ b) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1/t)*Real.exp (-b/t) ≤ Real.exp (-b) := by
  let u := 1/t
  have hu : 1 ≤ u := (one_le_div ht).mpr ht1
  have hExp : u ≤ Real.exp (u-1) := by linarith [Real.add_one_le_exp (u-1)]
  have hh := mul_le_mul_of_nonneg_right hExp (Real.exp_pos (-b*u)).le
  rw [← Real.exp_add] at hh
  have hexp : Real.exp (u-1+-b*u) ≤ Real.exp (-b) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)]
  convert hh.trans hexp using 1 ; dsimp [u]; ring

theorem current_labeled_small_variance_uniform (m L : ℕ) {a R T E₀ t : ℝ}
    (ha : 32 ≤ a) (hT : 1 ≤ T) (ht : 0 < t) (ht1 : t ≤ 1) :
    currentLabeledLowVarianceError m L a R t E₀ ≤
      labeledEarlyUniformError m L a R T (E₀/2) := by
  have ha0 : 0 ≤ a := by linarith
  have hT0 : 0 < T := by linarith
  have hpower (v : ℝ) : ((L:ℝ)*Real.exp v)^2=(L:ℝ)^2*Real.exp (2*v) := by
    rw [mul_pow,show (Real.exp v)^2=Real.exp (v+v) by rw [Real.exp_add,pow_two]]
    congr 1
    congr 1
    ring
  have h1 : (1/t)*((L:ℝ)*Real.exp (-a/(4*t)))^2 ≤
      ((L:ℝ)*Real.exp (-a/(16*T)))^2 := by
    have hb := inverse_variance_exponential (by linarith : 1 ≤ a/2) ht ht1
    have hExp : Real.exp (-(a/2)) ≤ Real.exp (-a/(8*T)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_le_neg_iff]
      apply (div_le_iff₀ (by positivity : 0 < 8*T)).mpr
      nlinarith
    have hh := mul_le_mul_of_nonneg_left (hb.trans hExp) (sq_nonneg (L:ℝ))
    rw [hpower,hpower,show 2*(-a/(4*t))=-(a/2)/t by ring,
      show 2*(-a/(16*T))=-a/(8*T) by ring]
    convert hh using 1 ; ring
  have h2 : (1/t)*((L:ℝ)*Real.exp (-a/(32*t))) ≤
      (L:ℝ)*Real.exp (-a/(128*T)) := by
    have hb := inverse_variance_exponential (by linarith : 1 ≤ a/32) ht ht1
    have hExp : Real.exp (-(a/32)) ≤ Real.exp (-a/(128*T)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div,neg_le_neg_iff]
      apply (div_le_iff₀ (by positivity : 0 < 128*T)).mpr
      nlinarith
    have hh := mul_le_mul_of_nonneg_left (hb.trans hExp) (Nat.cast_nonneg L : (0:ℝ) ≤ L)
    rw [show -(a/32)/t=-a/(32*t) by ring] at hh
    convert hh using 1 ; ring
  have hR1 : (R^2/t)*((L:ℝ)*Real.exp (-a/(4*t)))^2 ≤
      R^2*((L:ℝ)*Real.exp (-a/(16*T)))^2 := by
    convert mul_le_mul_of_nonneg_left h1 (sq_nonneg R) using 1 ; ring
  have hR2 : (R^2/t)*((L:ℝ)*Real.exp (-a/(32*t))) ≤
      R^2*((L:ℝ)*Real.exp (-a/(128*T))) := by
    convert mul_le_mul_of_nonneg_left h2 (sq_nonneg R) using 1 ; ring
  have hm2 : (4*(m:ℝ)/t)*((L:ℝ)*Real.exp (-a/(32*t))) ≤
      (4*(m:ℝ))*((L:ℝ)*Real.exp (-a/(128*T))) := by
    convert mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 4*m) using 1 ; ring
  unfold currentLabeledLowVarianceError labeledEarlyUniformError
  rw [show 2*(E₀/2)=E₀ by ring,mul_add,mul_add]
  apply add_le_add (add_le_add (add_le_add _ _) le_rfl) _
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (sq_nonneg R)]
    exact ENNReal.ofReal_le_ofReal hR1
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (sq_nonneg R)]
    exact ENNReal.ofReal_le_ofReal hR2
  · rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hm2

end DiffusionLower.CurrentManuscript
