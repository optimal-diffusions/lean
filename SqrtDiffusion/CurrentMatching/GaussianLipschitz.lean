import SqrtDiffusion.CurrentMatching.GaussianShift

/-! Sharp spatial Lipschitz constants of the actual shifted Gaussian fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.GaussianShift
open DiffusionLower DiffusionLower.Revision20261203
open _root_.DiffusionLower.Dense (padding projection)

theorem orthogonal_weighted_norm_sq {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) (z : Euc d) :
    ‖a • padding hd (projection hd z)+b • (z-padding hd (projection hd z))‖^2 =
      a^2*‖projection hd z‖^2+b^2*‖z-padding hd (projection hd z)‖^2 := by
  have ho : inner ℝ (padding hd (projection hd z)) (z-padding hd (projection hd z)) = 0 := by
    rw [DiffusionLower.Dense.inner_padding_projection,map_sub,DiffusionLower.Dense.projection_padding,sub_self,inner_zero_right]
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right,ho,mul_zero,add_zero,DiffusionLower.Dense.norm_padding]

theorem field_difference {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (x y : Euc d) :
    field hd m v t x-field hd m v t y =
      (-(t+(v:ℝ))⁻¹) • padding hd (projection hd (x-y)) +
      (-t⁻¹) • ((x-y)-padding hd (projection hd (x-y))) := by
  have hs (z : Euc 1) : compactModelField (gaussianReal m v) 1 t z =
      compactScalarCoord.symm (m/(t+v))-(t+(v:ℝ))⁻¹ • z := by
    rw [scalar_score _ _ ht]
    apply compactScalarCoord.injective
    simp only [LinearIsometryEquiv.apply_symm_apply,map_sub,map_smul,smul_eq_mul]
    ring
  unfold field DiffusionLower.Dense.embeddedField
  rw [ite_eq_left ht,ite_eq_left ht]
  simp only [DiffusionLower.Dense.localVariance,one_pow,div_one,inv_one,one_smul,
    DiffusionLower.Dense.localPoint,hs,map_sub,map_smul]
  module

theorem field_lipschitz {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (x y : Euc d) :
    ‖field hd m v t x-field hd m v t y‖ ≤ t⁻¹*‖x-y‖ := by
  have hden : 0 < t+(v:ℝ) := add_pos_of_pos_of_nonneg ht v.2
  have hab : (t+(v:ℝ))⁻¹ ≤ t⁻¹ := inv_le_inv₀ hden ht |>.2 (le_add_of_nonneg_right v.2)
  have hsq : ((t+(v:ℝ))⁻¹)^2 ≤ (t⁻¹)^2 :=
    (sq_le_sq₀ (inv_pos.mpr hden).le (inv_pos.mpr ht).le).2 hab
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [field_difference hd m v ht,orthogonal_weighted_norm_sq,mul_pow,neg_sq,neg_sq]
  have hn := DiffusionLower.Dense.norm_sub_padding_sq hd 1 (x-y) (0:Euc 1)
  simp only [smul_zero,map_zero,sub_zero] at hn
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖projection hd (x-y)‖)
  nlinarith

theorem exactScore_lipschitz {d : ℕ} (hd : 1 ≤ d) (m : ℝ) (v : ℝ≥0)
    {t : ℝ} (ht : 0 < t) (x y : Euc d) :
    ‖exactScore (prior hd m v) t x-exactScore (prior hd m v) t y‖ ≤ t⁻¹*‖x-y‖ := by
  rw [exactScore_prior hd m v ht,exactScore_prior hd m v ht]
  exact field_lipschitz hd m v ht x y

end SqrtDiffusion.CurrentMatching.GaussianShift
