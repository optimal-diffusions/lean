import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySignedTraceBound
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryDensityRemainder
import SqrtDiffusion.Algorithm.Execution.CoarseFrobeniusMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseAllAuxiliaryCoefficient
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexJacobianInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexDerivativeBound
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexFieldDerivative
import SqrtDiffusion.Predictor.RhoJ.PanelLocalAnalyticIntegral
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliarySignedTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexTraceBound
import SqrtDiffusion.Predictor.RhoJ.ComplexTimeDenominator
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexTraceData
import SqrtDiffusion.Predictor.RhoJ.CoarseWeightedRadial
import SqrtDiffusion.Predictor.RhoJ.CoarseHullJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseWeightedKL
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseComplexCorrection
import SqrtDiffusion.Predictor.RhoJ.CoarseHullScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseHullAbsoluteMoments
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegmentDensity
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine density distortion on every original Euler-to-auxiliary segment

All bounds are pointwise original-prefix conclusions. The determinant is
proved positive using the actual perturbed-Euler theorem. No retained-law
normalization or endpoint-to-segment density inference is used.
-/
noncomputable section
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open MeasureTheory Set
open Posterior Predictor Parameters
open scoped ENNReal RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)

def coarseAuxiliarySegmentDeriv (k : Fin J × HullIndex J) (θ : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  eulerJacobian prior s (3*h) x+θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar k x

def coarseAuxiliarySegmentRemainder (k : Fin J × HullIndex J) (θ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  4*((3*h)^2*Matrix.trace (channelCovMat prior s x)+(3*h)^2*frobeniusSq (channelCovMat prior s x)+
    ‖θ • coarseAuxPerturbation cρ prior hJ s h Cstar k x‖^2+
    clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar k x))

omit [DecidableEq ι] in
theorem hasFDerivAt_coarseAuxiliarySegment (hp : MemLp id 2 prior)
    (k : Fin J × HullIndex J) (θ : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (coarseAuxiliarySegment cρ prior hJ s h Cstar k θ)
      (coarseAuxiliarySegmentDeriv cρ prior hJ s h Cstar k θ x) x :=
  hasFDerivAt_eulerMap_add prior hp s (3*h)
    (hasFDerivAt_coarseAuxSegmentPerturbation cρ prior hJ s h Cstar hp k θ x)

variable {H : Type*} (eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Genuine scaled Frobenius control, including theta0 and degenerate covariance. -/
theorem coarseAuxiliarySegment_derivative_small (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    Real.sqrt (clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z))≤1/4 ∧
    clmFrobeniusSq (θ • coarseAuxPerturbationDeriv cρ prior hJ s h Cstar (k,a) z)≤1/16 := by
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
  have hd := coarseAuxiliarySegment_det_pos cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk a hθ
  have hl := coarseAuxiliarySegment_log_density_le cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hprior hm k hk a hθ
  have hs := Channel.outputDensity_pos prior s z
  have ht := Channel.outputDensity_pos prior (s+3*h) (coarseAuxiliarySegment cρ prior hJ s h Cstar (k,a) θ z)
  have hb := (Real.log_le_iff_le_exp (div_pos hs (mul_pos ht hd))).mp hl
  exact (div_le_iff₀ (mul_pos ht hd)).mp hb |>.trans_eq (by ring)

end SqrtDiffusion.RhoJ
