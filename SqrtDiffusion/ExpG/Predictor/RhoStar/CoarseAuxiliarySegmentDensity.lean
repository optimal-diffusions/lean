import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseWeightedRadialBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.RealHullJeffreys
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAllAuxiliaryCoefficient
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexCorrection
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexDerivativeBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexFieldDerivative
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexJacobianInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexTraceBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexTraceData
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullAbsoluteMoments
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealCovarianceTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreys
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealJeffreysTime
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseRealMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseScalarTrace
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseWeightedKL
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseWeightedRadial
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine density distortion on every original Euler-to-auxiliary segment

All bounds are pointwise original-prefix conclusions. The determinant is
proved positive using the actual perturbed-Euler theorem. No retained-law
normalization or endpoint-to-segment density inference is used.
-/
noncomputable section
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Posterior Predictor Parameters
open scoped ENNReal RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)

variable {H : Type*} (eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Genuine scaled Frobenius control, including theta0 and degenerate covariance. -/
theorem coarseAuxiliarySegment_derivative_small (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    Real.sqrt (clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z))≤1/4 ∧
    clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z)≤1/16 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseAuxiliaryDensity_derivative_small cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a
  have hs : Real.sqrt (clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z))≤1/4 := by
    rw [← norm_clmComplexEuclidean,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,
      norm_clmComplexEuclidean]
    exact (mul_le_mul_of_nonneg_left hd.1 hθ.1).trans (by linarith [hθ.2])
  have h0 : 0≤clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z) := frobeniusSq_nonneg _
  have he := Real.sq_sqrt h0
  have hn := Real.sqrt_nonneg (clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z))
  exact ⟨hs,by nlinarith⟩

/-- Starting covariance terms are unchanged; each scaled perturbation term is still at most1/16. -/
theorem coarseAuxiliarySegment_remainder_le_one (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    coarseAuxiliarySegmentRemainder cρ prior hJ s h Cstar (k,a) θ z≤1 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  obtain ⟨ht,hc,hv,_⟩ := coarseAuxiliaryDensity_terms cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a
  have hn : ‖θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) z‖≤
      ‖coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1]
    exact (mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)).trans_eq (one_mul _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hd := (coarseAuxiliarySegment_derivative_small cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a hθ).2
  unfold coarseAuxiliarySegmentRemainder
  linarith

/-- Positivity comes from the actual perturbed-Euler Jacobian, not from nonvanishing. -/
theorem coarseAuxiliarySegment_det_pos (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    0<(coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ z).det := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := (coarseAuxiliarySegment_derivative_small cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a hθ).2
  exact (outputDensity_le_perturbedEulerPoint prior s (3*h) (by linarith [p.step_pos])
    (by linarith [Real.log_two_lt_d9]) z
    (θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) z)
    (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z) (by linarith)).1

variable (hprior : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≠∞)
include hprior

/-- The exact signed allowance plus the actual quadratic remainder gives3/2 on the full segment. -/
theorem coarseAuxiliarySegment_log_density_le (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    Real.log (Channel.outputDensity prior s z/
      (Channel.outputDensity prior (s+3*h) (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ z)*
        (coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ z).det))≤3/2 := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := (coarseAuxiliarySegment_derivative_small cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a hθ).2
  have hl := log_outputDensity_div_le_perturbedEulerPoint prior s (3*h) (by linarith [p.step_pos])
    (by linarith [Real.log_two_lt_d9]) z
    (θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) z)
    (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z) (by linarith)
  rw [channelEulerPoint_eq_eulerMap_add] at hl
  have hr := coarseAuxiliarySegment_remainder_le_one cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a hθ
  have hs := coarseAuxSegmentPerturbation_signedTrace_abs_le_half cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) hm k hk a hθ
  have hab := le_abs_self (⟪z-Channel.posteriorMean prior s z,
    θ • coarseAuxPerturbation cρ prior hJ s h Cstar (k,a) z⟫-
    Channel.operatorTrace (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z))
  change _≤_+coarseAuxiliarySegmentRemainder cρ prior hJ s h Cstar (k,a) θ z at hl
  exact hl.trans (by linarith)

/-- Original channel densities and genuine positive determinant, with no retained mass factor. -/
theorem coarseAuxiliarySegment_density_le (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    Channel.outputDensity prior s z≤Real.exp (3/2)*
      Channel.outputDensity prior (s+3*h) (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ z)*
        (coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar (k,a) θ z).det := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hd := coarseAuxiliarySegment_det_pos cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a hθ
  have hl := coarseAuxiliarySegment_log_density_le cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hprior hm k hk a hθ
  have hs := Channel.outputDensity_pos prior s z
  have ht := Channel.outputDensity_pos prior (s+3*h) (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ z)
  have hb := (Real.log_le_iff_le_exp (div_pos hs (mul_pos ht hd))).mp hl
  exact (div_le_iff₀ (mul_pos ht hd)).mp hb |>.trans_eq (by ring)

end SqrtDiffusion.RhoStar.ExpG

