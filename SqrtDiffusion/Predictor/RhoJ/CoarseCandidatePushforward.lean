import SqrtDiffusion.Predictor.RhoJ.CoarseCandidateDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivity
import SqrtDiffusion.Oracle.NominalLawDomination
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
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
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseDensityRemainder
import SqrtDiffusion.Predictor.RhoJ.CoarseSignedDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusPrefix
import SqrtDiffusion.Predictor.RhoJ.CoarseCompleteTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseTimeJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseVectorTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseCanonicalJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseScalarTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealCovarianceTrace
import SqrtDiffusion.Predictor.RhoJ.CoarseRealMoment
import SqrtDiffusion.Algorithm.Execution.CoarseCandidatePushforward
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual real-candidate pushforward on measurable retained starting sets

The measurable carrier is explicit. No measurability of the image of an arbitrary
history event is inferred. All derivative, injectivity and pointwise-density
premises of change of variables are proved from the literal good prefix.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Parameters Predictor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hprior p h3 hC heps hepsL

/-- Domination of the real candidate values by `q_u` on a measurable set `S` of certified starting
points, for a restricted measure `μ ≤ q_s` (`prop:exact-score`(a), candidate values at real times). -/
theorem coarseCandidate_pushforward_carrier (m : ℕ) (hm : m≤J) (k : Fin J) (hk : k.val≤m)
    (u : ℝ) (hu : u∈Set.Icc s (s+h))
    {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S)
    (hgood : ∀ x ∈ S, RhoGood cρ prior hJ s h Cstar eps L b d1 x m)
    (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ≤Channel.outputLaw prior s) :
    (μ.restrict S).map (canonicalCoarsePicard prior hJ s h (k.val+1) u)≤
      ENNReal.ofReal (Real.exp (lebesgueLog (J-1)*(13*interpolationRemainderConstant 2*
        coarseTrajectoryQ J b/h)*(u-s)+1)) • Channel.outputLaw prior u := by
  have hp := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hi := (coarseInjectivity_prefix cρ prior hJ s h Cstar eps L b d1
    hp p h3 hC heps hepsL m hm (k.val+1) (by omega) u hu).mono (fun x hx => hgood x hx)
  rw [Channel.outputLaw_eq_withDensity] at hμ ⊢
  refine Oracle.map_restrict_le_of_density_distortion volume hS
    (T' := canonicalCoarseJacobian prior hJ s h (k.val+1) u)
    (measurable_canonicalCoarsePicard prior hJ s h hp (k.val+1) u)
    (fun x _ => (hasFDerivAt_canonicalCoarsePicard prior hJ s h hp (k.val+1) u x).hasFDerivWithinAt)
    hi (fun x => (Channel.outputDensity_pos prior u x).le) hμ ?_
  intro x hx
  have hd := coarseCandidateDensity_pointwise cρ prior hprior hJ s h Cstar eps L b d1
    x m (hgood x hx) p h3 hC heps hepsL hm k hk u hu
  rw [abs_of_pos hd.1]
  exact hd.2.trans_eq (by ring)

end SqrtDiffusion.RhoJ
