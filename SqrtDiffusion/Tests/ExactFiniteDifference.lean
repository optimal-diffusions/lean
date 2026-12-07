import SqrtDiffusion.Tests.FiniteDifferenceMoments
import Mathlib.Analysis.Calculus.MeanValue

/-! # Deterministic exact posterior finite differences from actual local derivatives -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def finiteDifferenceLambda (u : ℝ) (x : E) : ℝ := 1024 * finiteDifferenceRadius u x ^ 3

def finiteDifferenceBaseStep (u : ℝ) (x g : E) : ℝ :=
  1 / (100 * finiteDifferenceLambda u x * (1 + ‖g‖) ^ 3)

def exactPosteriorFiniteDifference (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (x g : E) (ε : ℝ) : E :=
  ε⁻¹ • (Channel.posteriorMean μ u (x + ε • g) - Channel.posteriorMean μ u x)

/-- A deterministic first-order remainder bound from genuine posterior covariance derivatives. -/
theorem exactPosteriorFiniteDifference_remainder (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (u : ℝ) (x g : E) (ε : ℝ) (hε : 0 < ε) (hstep : ε * ‖g‖ ≤ 1) :
    ‖exactPosteriorFiniteDifference μ u x g ε - Channel.posteriorCovariance μ u x g‖ ≤
      160 * ε * finiteDifferenceRadius u x ^ 3 * ‖g‖ ^ 2 := by
  let K := 160 * finiteDifferenceRadius u x ^ 3
  let C := Channel.posteriorCovariance μ u
  let m := Channel.posteriorMean μ u
  have hK : 0 ≤ K := by
    dsimp [K]
    have hR := finiteDifferenceRadius_ge_one u x
    positivity
  have hcov (w : E) (hw : ‖w - x‖ ≤ 1) : ‖C w - C x‖ ≤ K * ‖w - x‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (Channel.hasFDerivAt_posteriorCovariance_centered μ hμ u y).differentiableAt)
      (fun y hy => finiteDifference_covariance_derivative_bound μ hμ hm u x y
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy))
      (convex_closedBall x 1) (by simp) (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw)
  let r : ℝ → E := fun t => m (x + t • g) - m x - t • C x g
  have hdr (t : ℝ) : HasDerivAt r ((C (x + t • g) - C x) g) t := by
    have hline : HasDerivAt (fun t : ℝ => x + t • g) g t :=
      by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const g).const_add x
    have hmean := (Channel.hasFDerivAt_posteriorMean μ hμ u (x + t • g)).comp_hasDerivAt t hline
    convert (hmean.sub_const (m x)).sub ((hasDerivAt_id t).smul_const (C x g)) using 1
    · rfl
    · simp only [sub_apply, one_smul]
      rfl
  have hbound (t : ℝ) (ht : t ∈ Ico 0 ε) :
      ‖(C (x + t • g) - C x) g‖ ≤ K * ε * ‖g‖ ^ 2 := by
    have ht0 : 0 ≤ t := ht.1
    have hte : t ≤ ε := ht.2.le
    have hw : ‖(x + t • g) - x‖ ≤ 1 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact (mul_le_mul_of_nonneg_right hte (norm_nonneg g)).trans hstep
    have hn := (C (x + t • g) - C x).le_opNorm g
    have hc := mul_le_mul_of_nonneg_right (hcov (x + t • g) hw) (norm_nonneg g)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hc
    have hmul := mul_le_mul_of_nonneg_left hte (show 0 ≤ K * ‖g‖ ^ 2 by positivity)
    nlinarith
  have hres := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hdr t).hasDerivWithinAt) hbound ε (right_mem_Icc.mpr hε.le)
  have hnorm : ‖r ε‖ ≤ K * ε ^ 2 * ‖g‖ ^ 2 := by
    convert hres using 1
    · simp [r]
    · ring
  have heq : exactPosteriorFiniteDifference μ u x g ε - C x g = ε⁻¹ • r ε := by
    dsimp [exactPosteriorFiniteDifference, r, m, C]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
  have hh := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hε.le)
  apply hh.trans_eq
  dsimp [K]
  field_simp

/-- The source step proves both deterministic exact-score errors, including zero directions and dimension zero. -/
theorem exactPosteriorFiniteDifference_accuracy (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ))
    (u : ℝ) (x g : E) (δ ε : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) (hε : 0 < ε)
    (hsmall : ε ≤ δ * finiteDifferenceBaseStep u x g) :
    ‖exactPosteriorFiniteDifference μ u x g ε - Channel.posteriorCovariance μ u x g‖ ≤
      δ / (200 * (1 + ‖g‖)) ∧
    |⟪g, exactPosteriorFiniteDifference μ u x g ε - Channel.posteriorCovariance μ u x g⟫| ≤ δ / 200 := by
  let R := finiteDifferenceRadius u x
  let Λ := finiteDifferenceLambda u x
  let G := ‖g‖
  have hR : 1 ≤ R := finiteDifferenceRadius_ge_one u x
  have hR0 : 0 ≤ R := by linarith
  have hΛ : 0 < Λ := by dsimp [Λ, finiteDifferenceLambda]; positivity
  have hΛone : 1 ≤ Λ := by
    dsimp [Λ, finiteDifferenceLambda]
    change 1 ≤ 1024 * R ^ 3
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hR 3]
  have hG : 0 ≤ G := norm_nonneg g
  have hGp : 0 < 1 + G := by linarith
  have hden : 0 < 100 * Λ * (1 + G) ^ 3 := by positivity
  have heps : ε * (100 * Λ * (1 + G) ^ 3) ≤ δ := by
    have hh := hsmall
    change ε ≤ δ * (1 / (100 * Λ * (1 + G) ^ 3)) at hh
    rw [mul_one_div] at hh
    exact (le_div_iff₀ hden).mp hh
  have hgpow : G ≤ (1 + G) ^ 3 := by nlinarith [pow_nonneg hG 3]
  have hdenG : G ≤ 100 * Λ * (1 + G) ^ 3 := by
    have hp : 1 ≤ 100 * Λ := by linarith
    have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ (1 + G) ^ 3 by positivity)
    linarith
  have hstep : ε * ‖g‖ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdenG hε.le
    exact (hh.trans heps).trans hδone
  have hrem := exactPosteriorFiniteDifference_remainder μ hμ hm u x g ε hε hstep
  have hhalf : ‖exactPosteriorFiniteDifference μ u x g ε - Channel.posteriorCovariance μ u x g‖ ≤
      ε * Λ / 2 * G ^ 2 := by
    apply hrem.trans
    dsimp [Λ, finiteDifferenceLambda, R, G]
    have hh : 0 ≤ ε * finiteDifferenceRadius u x ^ 3 * ‖g‖ ^ 2 := by positivity
    nlinarith
  have hfinal : ‖exactPosteriorFiniteDifference μ u x g ε - Channel.posteriorCovariance μ u x g‖ ≤
      δ / (200 * (1 + G)) := by
    apply (le_div_iff₀ (show 0 < 200 * (1 + G) by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right hhalf (show 0 ≤ 200 * (1 + G) by positivity)
    have hg2 : G ^ 2 ≤ (1 + G) ^ 2 := by nlinarith
    have hs := mul_le_mul_of_nonneg_left hg2 (show 0 ≤ 100 * ε * Λ * (1 + G) by positivity)
    have hprod : (ε * Λ / 2 * G ^ 2) * (200 * (1 + G)) ≤ ε * (100 * Λ * (1 + G) ^ 3) := by
      convert hs using 1 <;> ring
    exact (hm.trans hprod).trans heps
  refine ⟨hfinal, ?_⟩
  have hn := norm_inner_le_norm (𝕜 := ℝ) g
    (exactPosteriorFiniteDifference μ u x g ε - Channel.posteriorCovariance μ u x g)
  rw [Real.norm_eq_abs] at hn
  have hh := mul_le_mul_of_nonneg_left hfinal hG
  have hr : G * (δ / (200 * (1 + G))) ≤ δ / 200 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 200 * (1 + G) by positivity)).mpr
    nlinarith
  exact hn.trans (hh.trans hr)

end SqrtDiffusion.Tests
