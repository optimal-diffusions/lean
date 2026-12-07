import SqrtDiffusion.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Control

/-! # Genuine tested-posterior inputs at positive covariance scale

These are finite posterior hypotheses, not a trajectory or coefficient oracle.
The executed-test induction supplies them from the original accepted slots. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Posterior
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The source exponent is fixed at the genuine nominal value `1/32`. -/
structure PositiveTrajectoryTested (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (L D Q δ : ℝ) : Prop where
  scale_pos : 0 < L
  one_le_D : 1 ≤ D
  Q_nonneg : 0 ≤ Q
  Q_small : Q ≤ trajKLThreshold
  delta_nonneg : 0 ≤ δ
  time_ge : ∀ i, s ≤ u i
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L
  cov_tested : ∀ i, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (u i) (x i))) ≤ L
  exp_start : PosteriorExpMoment prior s z (1/32) D
  exp_tested : ∀ i, PosteriorExpMoment prior (u i) (x i) (1/32) D
  scale : ∀ i, Real.exp (u i-s) ≤ 2
  disp : ∀ i, ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ ≤ δ
  kl : ∑ i, InformationTheory.klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (u i) (x i)) ≤ ENNReal.ofReal Q

/-- Uniform upper budget for the common-centre moments. -/
def positiveTrajectoryBudget (L D Q δ : ℝ) : ℝ := 6 * D + Q * L + δ ^ 2

variable {prior} {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ}
  {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}

theorem PositiveTrajectoryTested.toTestedHyp
    (h : PositiveTrajectoryTested prior s z u x L D Q δ) :
    PosteriorTestedHyp prior s z Finset.univ u x L Q :=
  { time_ge := fun i _ => h.time_ge i
    L_nonneg := h.scale_pos.le
    cov_start := h.cov_start
    cov_tested := fun i _ => h.cov_tested i
    J_nonneg := h.Q_nonneg
    J_le_half := h.Q_small.trans trajKLThreshold_le_half
    kl_le := h.kl }

theorem PositiveTrajectoryTested.one_le_budget
    (h : PositiveTrajectoryTested prior s z u x L D Q δ) :
    1 ≤ positiveTrajectoryBudget L D Q δ := by
  unfold positiveTrajectoryBudget
  nlinarith [h.one_le_D, mul_nonneg h.Q_nonneg h.scale_pos.le, sq_nonneg δ]

/-- Full genuine common-centre integrability and bound, at the fixed exponent `1/80`. -/
theorem PositiveTrajectoryTested.common_exp
    (h : PositiveTrajectoryTested prior s z u x L D Q δ) :
    (Integrable (fun y => Real.exp ((1/80) * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior s z) ∧
      (∫ y, Real.exp ((1/80) * channelExpMomentStatistic prior s z y)
        ∂Channel.posterior prior s z) ≤ Real.exp (positiveTrajectoryBudget L D Q δ)) ∧
    ∀ i, Integrable (fun y => Real.exp ((1/80) * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior (u i) (x i)) ∧
      (∫ y, Real.exp ((1/80) * channelExpMomentStatistic prior s z y)
        ∂Channel.posterior prior (u i) (x i)) ≤ Real.exp (positiveTrajectoryBudget L D Q δ) := by
  have hc := h.toTestedHyp.sharp_common_exp_moment_family (by norm_num)
    (by linarith [h.one_le_D]) h.exp_start (fun i _ => h.exp_tested i)
    (fun i _ => h.scale i) (fun i _ => h.disp i)
  norm_num only [show (2:ℝ)*(1/32)/5 = 1/80 by norm_num] at hc
  have hb := sharpCommonCentre_budget h.Q_nonneg
    (h.Q_small.trans trajKLThreshold_le_half) h.scale_pos.le h.one_le_D
    (by norm_num : (1:ℝ) ≤ 2) le_rfl h.delta_nonneg
  have he : Real.exp (D + (1/80) * sharpCommonCentreOffset Q L (1/32) D
      (commonCentreWidth Q L 2 δ)) ≤ Real.exp (positiveTrajectoryBudget L D Q δ) := by
    apply Real.exp_le_exp.mpr
    simpa only [positiveTrajectoryBudget, div_eq_mul_inv, one_mul, mul_comm] using hb
  exact ⟨⟨hc.1.1, hc.1.2.trans he⟩, fun i => ⟨(hc.2 i (Finset.mem_univ i)).1,
    (hc.2 i (Finset.mem_univ i)).2.trans he⟩⟩

theorem PositiveTrajectoryTested.interpolationRegime
    (h : PositiveTrajectoryTested prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar) :
    InterpolationRegime (Channel.posterior prior s z) Finset.univ σ
      (fun i => Channel.posterior prior (u i) (x i)) 2 (2/5) :=
  { absolutelyContinuous := fun i _ => posterior_absolutelyContinuous_posterior prior s (u i) z (x i)
    K_nonneg := by norm_num
    cap := by norm_num
    re_nonneg := fun i _ => hσ.re_nonneg i
    im_le := fun i _ => (hσ.im_le i).trans (by linarith [hσ.re_nonneg i])
    mass_le := by simpa using hσ.sum_re_le.trans (by norm_num)
    kl_small := h.kl.trans (ENNReal.ofReal_le_ofReal h.Q_small) }

/-- The original interpolation interface with its genuine uniform KL threshold. -/
theorem PositiveTrajectoryTested.interpolationHyp
    (h : PositiveTrajectoryTested prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar) :
    PosteriorInterpolationHyp prior s z Finset.univ u x σ 2 (2/5) L :=
  { time_ge := fun i _ => h.time_ge i
    K_nonneg := by norm_num
    cap := by norm_num
    re_nonneg := fun i _ => hσ.re_nonneg i
    im_le := fun i _ => (hσ.im_le i).trans (by linarith [hσ.re_nonneg i])
    mass_le := by simpa using hσ.sum_re_le.trans (by norm_num)
    L_nonneg := h.scale_pos.le
    cov_start := h.cov_start
    cov_tested := fun i _ => h.cov_tested i
    kl_small := h.kl.trans (ENNReal.ofReal_le_ofReal h.Q_small) }
end SqrtDiffusion.Posterior
