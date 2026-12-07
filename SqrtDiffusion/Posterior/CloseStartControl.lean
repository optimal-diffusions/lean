import SqrtDiffusion.Parameters.CoarseTrajectoryDisplacementBudget
import SqrtDiffusion.Tests.EqualTimeJeffreys
import SqrtDiffusion.Posterior.HellingerCommonCentre
import SqrtDiffusion.Posterior.EulerDensity
import SqrtDiffusion.Parameters.DirApproxSchedResidual

/-!
# Starting-posterior proximity from the two source norm hypotheses

The point and posterior-mean distances are assumed at matching polynomial
logarithmic scales. No collision and no posterior-divergence premise occurs.
The precise statement was independently reviewed by `upper_sharp` and approved
by the coordinator before implementation (2026-10-20).
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open SqrtDiffusion.Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

/-- The matching point/mean scale pays a starting Jeffreys budget of b^-2. -/
theorem close_start_product_budget :
    (coarseTrajectoryDelta J b h L Cstar)^2 / h ≤ 1 / b^2 := by
  have hb := p.b_pos
  have hh := p.step_pos
  have hj := p.J_real
  have hj1 : 1 ≤ (J : ℝ) := by linarith
  have hpart := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.1
  have hj6 : (J : ℝ)^6 ≤ b^2 := by
    have hs := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg J) 3) p.J_cube_le_b 2
    simpa only [← pow_mul] using hs
  have hj5 : (J : ℝ)^5 ≤ b^2 :=
    (pow_le_pow_right₀ hj1 (by norm_num : 5 ≤ 6)).trans hj6
  have hcoef : coarseTrajectoryA^2 * Cstar^2 * (J : ℝ)^8 ≤ b^3 := by
    have hm := mul_le_mul hpart hj5 (pow_nonneg (Nat.cast_nonneg J) 5) hb.le
    convert hm using 1 <;> ring
  have he : (coarseTrajectoryDelta J b h L Cstar)^2 / h =
      (coarseTrajectoryA^2 * Cstar^2 * (J : ℝ)^8) / b^5 := by
    unfold coarseTrajectoryDelta
    rw [mul_pow, Real.sq_sqrt (div_nonneg p.tolerance_pos.le hb.le)]
    calc _ = (coarseTrajectoryA^2 * Cstar^2 * (J : ℝ)^8) * (h*L) / b := by
           field_simp
         _ = _ := by rw [p.product]; field_simp
  rw [he]
  calc _ ≤ b^3 / b^5 := div_le_div_of_nonneg_right hcoef (pow_nonneg hb.le 5)
       _ = 1 / b^2 := by field_simp

end SqrtDiffusion.Parameters.CoarseTrajectoryScale

namespace SqrtDiffusion.Posterior
open SqrtDiffusion.Parameters
variable {ι : Type*} [Fintype ι]

/-- Both close-start source norms imply a small genuine Jeffreys divergence. -/
theorem close_start_jeffreys_le
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (s : ℝ) (z₀ z₁ : EuclideanSpace ℝ ι)
    (hz : ‖z₁-z₀‖ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hm : ‖Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀‖ ≤
      coarseTrajectoryDelta J b h L Cstar / h) :
    jeffreysDiv (Channel.posterior prior s z₀) (Channel.posterior prior s z₁) ≤
      ENNReal.ofReal (1/b^2) := by
  have hreal : (jeffreysDiv (Channel.posterior prior s z₀)
      (Channel.posterior prior s z₁)).toReal ≤ 1/b^2 := by
    rw [jeffreysDiv_comm, Tests.toReal_jeffreys_equalTime]
    calc _ ≤ ‖z₁-z₀‖ * ‖Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀‖ :=
           (le_abs_self _).trans (abs_real_inner_le_norm _ _)
         _ ≤ coarseTrajectoryDelta J b h L Cstar * (coarseTrajectoryDelta J b h L Cstar / h) :=
           mul_le_mul hz hm (norm_nonneg _) p.delta_nonneg
         _ = (coarseTrajectoryDelta J b h L Cstar)^2 / h := by ring
         _ ≤ 1/b^2 := p.close_start_product_budget
  rw [← ENNReal.ofReal_toReal (Tests.jeffreys_equalTime_ne_top prior s z₀ z₁)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The same norm-only assumptions give both forward KLs and squared Hellinger.
The divergences are finite genuine posterior divergences, not toReal fillers. -/
theorem close_start_divergence_control
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (s : ℝ) (z₀ z₁ : EuclideanSpace ℝ ι)
    (hz : ‖z₁-z₀‖ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hm : ‖Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀‖ ≤
      coarseTrajectoryDelta J b h L Cstar / h) :
    klDiv (Channel.posterior prior s z₀) (Channel.posterior prior s z₁) ≤ ENNReal.ofReal (1/b^2) ∧
    klDiv (Channel.posterior prior s z₁) (Channel.posterior prior s z₀) ≤ ENNReal.ofReal (1/b^2) ∧
    squaredHellinger (Channel.posterior prior s z₀) (Channel.posterior prior s z₁) ≤ 1/b^2 := by
  have hj := close_start_jeffreys_le prior p s z₀ z₁ hz hm
  refine ⟨(klDiv_le_jeffreysDiv _ _).trans hj, ?_, ?_⟩
  · exact (klDiv_le_jeffreysDiv _ _).trans ((jeffreysDiv_comm _ _).le.trans hj)
  · exact squaredHellinger_le_of_jeffreysDiv_le _ _ _ (by positivity) hj

/-- Internal geometric interface shared by close-start and historical
collision-derived proofs. Source-facing endpoints must construct this from raw
point/mean norm assumptions; it is not an extra source hypothesis. -/
structure CoarseTwoStartControl
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s h b δ : ℝ) (z₀ z₁ : EuclideanSpace ℝ ι) : Prop where
  initial_hellinger : squaredHellinger (Channel.posterior prior s z₀)
    (Channel.posterior prior s z₁) ≤ 1/b
  starting_distance : ‖z₁-z₀‖ ≤ 2*δ
  euler_distance : ‖eulerMap prior s (3*h) z₁-eulerMap prior s (3*h) z₀‖ ≤ 2*δ

/-- The three geometric interface facts follow from the two original close-start
norms and starting covariances, with no collision or tested-family premise. -/
theorem coarseTwoStartControl_of_close
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (s : ℝ) (z₀ z₁ : EuclideanSpace ℝ ι)
    (h3 : 3*h ≤ Real.log 2) (hC : 32 ≤ Cstar)
    (hz : ‖z₁-z₀‖ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hm : ‖Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀‖ ≤
      coarseTrajectoryDelta J b h L Cstar / h)
    (hc₀ : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z₀)) ≤ 12*L)
    (hc₁ : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z₁)) ≤ 12*L) :
    CoarseTwoStartControl prior s h b (coarseTrajectoryDelta J b h L Cstar) z₀ z₁ := by
  have hb := p.b_pos
  have hh := p.step_pos
  have hL := p.tolerance_pos
  have hδ := p.delta_nonneg
  have hb2 : b ≤ b^2 := by nlinarith [p.large]
  have hH : squaredHellinger (Channel.posterior prior s z₀)
      (Channel.posterior prior s z₁) ≤ 1/b :=
    (close_start_divergence_control prior p s z₀ z₁ hz hm).2.2.trans
      (div_le_div_of_nonneg_left (by norm_num) hb hb2)
  have hb8 : 8 ≤ b := p.J_cube.trans p.J_cube_le_b
  have hsmall : 1/b ≤ 1/2 := by rw [div_le_iff₀ hb]; linarith
  have hmSq : ‖Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀‖^2 ≤
      96 * (L/b) := by
    have hm' := norm_sq_testedMeanOffset_le_hellinger prior z₀ z₁ le_rfl hsmall
      (show 0 ≤ 12*L by positivity) hc₀ hc₁ hH
    simpa only [testedMeanOffset, sub_self, Real.exp_zero, one_smul] using
      hm'.trans_eq (by ring)
  have hroot := Real.sq_sqrt (div_nonneg hL.le hb.le)
  have hm10 : ‖Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀‖ ≤
      10 * Real.sqrt (L/b) := by
    nlinarith [norm_nonneg (Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀),
      Real.sqrt_nonneg (L/b)]
  have hx0 : 0 ≤ 3*h := by positivity
  have hx1 : 3*h ≤ 1 := h3.trans (by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith)
  have he : Real.exp (3*h)-1 ≤ 9*h := by
    have ht := SqrtDiffusion.Parameters.exp_sub_one_le_three_mul hx0 hx1
    linarith
  have he0 : 0 ≤ Real.exp (3*h)-1 := by linarith [Real.one_le_exp hx0]
  have hA : 1 ≤ Real.sqrt (6 * interpolationRemainderConstant 2) := by
    apply Real.le_sqrt_of_sq_le
    have hr := one_le_interpolationRemainderConstant_two
    nlinarith
  have hA90 : 90 ≤ coarseTrajectoryA * Cstar * (J : ℝ)^4 := by
    have hj4 : 1 ≤ (J : ℝ)^4 := one_le_pow₀ (show 1 ≤ (J : ℝ) by linarith [p.J_real])
    have ha : 6912 ≤ coarseTrajectoryA := by unfold coarseTrajectoryA; linarith
    have hprod : (6912 : ℝ) * 32 ≤ coarseTrajectoryA * Cstar :=
      mul_le_mul ha hC (by norm_num) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hj4
      (show 0 ≤ coarseTrajectoryA * Cstar by positivity [coarseTrajectoryA_pos])
    nlinarith
  have hdrift : (Real.exp (3*h)-1) *
      ‖Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀‖ ≤
      coarseTrajectoryDelta J b h L Cstar := by
    have hm' := mul_le_mul he hm10 (norm_nonneg _) (by positivity : 0 ≤ 9*h)
    have hcoef := mul_le_mul_of_nonneg_right hA90
      (show 0 ≤ h * Real.sqrt (L/b) by positivity)
    unfold coarseTrajectoryDelta
    nlinarith
  refine ⟨hH, hz.trans (by linarith), ?_⟩
  have heq : eulerMap prior s (3*h) z₁-eulerMap prior s (3*h) z₀ =
      (z₁-z₀)+(Real.exp (3*h)-1) •
        (Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀) := by
    unfold eulerMap
    module
  rw [heq]
  have ht := norm_add_le (z₁-z₀) ((Real.exp (3*h)-1) •
    (Channel.posteriorMean prior s z₁ - Channel.posteriorMean prior s z₀))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he0] at ht
  linarith

end SqrtDiffusion.Posterior
