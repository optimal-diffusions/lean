import SqrtDiffusion.Predictor.RhoJ.CoarseDensityRemainder
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseSignedDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseCompleteTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseTimeJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseVectorTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseCanonicalJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.Algorithm.Execution.CoarseCandidateDensity
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Paid pointwise Jacobian-weighted real-candidate density distortion

This pointwise inequality is not a restricted-pushforward theorem. Both the
actual derivative and positive determinant are explicit.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior hg p h3 hC heps hepsL

/-- The original good prefix pays the full pointwise logarithmic density distortion. -/
theorem coarseCandidateDensity_log (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (canonicalCoarsePicard prior hJ s h (k.val+1) u)
      (canonicalCoarseJacobian prior hJ s h (k.val+1) u z) z ∧
    0<(canonicalCoarseJacobian prior hJ s h (k.val+1) u z).det ∧
    Real.log (Channel.outputDensity prior s z/
      (Channel.outputDensity prior u (canonicalCoarsePicard prior hJ s h (k.val+1) u z)*
        (canonicalCoarseJacobian prior hJ s h (k.val+1) u z).det))≤
      lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h)*(u-s)+1 := by
  have hnext : k.val+1≤min (m+1) J := by omega
  have hd := coarseSignedDensity_prefix cρ prior hJ s h hprior Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k.val hnext u hu
  have hs := coarseCompleteTrace_next cρ prior hprior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk u hu
  rw [coarsePicardPerturbation_signedTrace_succ prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) p.step_pos] at hs
  have hr := coarseDensityRemainder_le_one cρ prior hprior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm (k.val+1) hnext u hu
  refine ⟨hasFDerivAt_canonicalCoarsePicard prior hJ s h
    (memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior) _ u z,hd.1,?_⟩
  exact hd.2.trans (add_le_add ((le_abs_self _).trans hs) hr)

/-- Exponentiation uses the actual positive output density and determinant. -/
theorem coarseCandidateDensity_pointwise (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    0<(canonicalCoarseJacobian prior hJ s h (k.val+1) u z).det ∧
    Channel.outputDensity prior s z≤
      Real.exp (lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h)*(u-s)+1)*
      (Channel.outputDensity prior u (canonicalCoarsePicard prior hJ s h (k.val+1) u z)*
        (canonicalCoarseJacobian prior hJ s h (k.val+1) u z).det) := by
  have hd := (coarseCandidateDensity_log cρ prior hprior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm k hk u hu).2
  have hden := mul_pos (Channel.outputDensity_pos prior u
    (canonicalCoarsePicard prior hJ s h (k.val+1) u z)) hd.1
  exact ⟨hd.1,(div_le_iff₀ hden).1 ((Real.log_le_iff_le_exp
    (div_pos (Channel.outputDensity_pos prior s z) hden)).1 hd.2)⟩

end SqrtDiffusion.RhoJ
