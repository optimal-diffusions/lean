import SqrtDiffusion.Predictor.RhoStar.RhoGood
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullAnalytic
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullConvergence
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.ActualHullMoments
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullCovariance
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullMeanNorm
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! # The certificate hypotheses of the exact-score comparison at `ρ_* = 26/25`

`prop:approximate-exact-counterpart` requires, at the tested points of the exact-score
construction, the covariance, mean displacement, mixed-time Jeffreys and equal-time Jeffreys
certificates, and the exponential moment bound `eq:exp-moment`.  The structure `RhoGood` is the
record-free statement of these hypotheses at a starting point `z`, with the auxiliary points of
the first `m` Picard rows formed with `ρ_* = 26/25`; it replaces the execution record
`CoarseTrajectoryGoodPrefix` of the exact-score program (no seed, test history or false decision
event is involved).  The certificates at an auxiliary point are the conclusions of the second
moment test (covariance and mean offset); the equal-time Jeffreys certificate is derived from them
(`coarseTrajectory_auxiliary_kl`), as in the manuscript.

The parameter `eps` is the tolerance of the (non-executed) tests and plays no role in the
definition; it is kept so that all statements have the argument pattern of the `Coarse*` chain.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution Posterior Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}

variable (cρ : ℝ)
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)

variable (ϑ) in
/-- Record-free good starting point: certificates at the starting point, the Euler look-ahead
point and the auxiliary points of the first `m` rows (formed with `ρ_* = 26/25`), with the exponent `ϑ ∈ (0, 1/32]`
of the exponential moment bound as a parameter (`RhoStar.RhoGood` is the case `ϑ = 1/32`).  The level is
`16 d₁`; a level `K ≥ 16 d₁` is reduced to it by Jensen's inequality (exponent and level divided by `K/(16 d₁)`). -/
structure RhoGood (cρ : ℝ) [RhoStarOK J cρ] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ) (z : EuclideanSpace ℝ ι) (m : ℕ) : Prop where
  exp_start : PosteriorExpMoment prior s z ϑ (16*d1)
  exp_euler : PosteriorExpMoment prior (s+3*h) (coarseTrajectoryEuler prior s h z) ϑ (16*d1)
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12*L
  cov_euler : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+3*h)
    (coarseTrajectoryEuler prior s h z))) ≤ 12*L
  mean_euler : ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z
    (coarseTrajectoryEuler prior s h z)‖^2 ≤ 3*L
  kl_euler : klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2/b)
  aux : ∀ k : Fin J, k.val<m → ∀ a : HullIndex J,
    AuxMomentCert prior s (Real.exp (3*h)) L z (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)) ∧
    PosteriorExpMoment prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a))
      ϑ (16*d1)
  theta_pos : 0 < ϑ
  theta_le : ϑ ≤ 1 / 32

variable {cρ prior hJ s h Cstar eps L b d1}
theorem RhoGood.mono {z : EuclideanSpace ℝ ι} {m n : ℕ}
    (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m) (hn : n≤m) :
    RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z n :=
  ⟨hg.1,hg.2,hg.3,hg.4,hg.5,hg.6,fun k hk a => hg.aux k (hk.trans_le hn) a,hg.theta_pos,hg.theta_le⟩

variable (cρ prior hJ s h Cstar eps L b d1)
variable (z : EuclideanSpace ℝ ι) (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
include hg

theorem coarseTrajectoryGoodPrefix_prefix (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
    (h3 : 3*h≤Real.log 2) (heps : 0<eps) (hepsL : eps≤L) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12*L ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+3*h) (coarseTrajectoryEuler prior s h z))) ≤ 12*L ∧
    ‖Tests.testedMeanOffset prior s (Real.exp (3*h)) z (coarseTrajectoryEuler prior s h z)‖^2 ≤ 3*L ∧
    klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s+3*h) (coarseTrajectoryEuler prior s h z)) ≤ ENNReal.ofReal (2/b) :=
  ⟨hg.cov_start, hg.cov_euler, hg.mean_euler, hg.kl_euler⟩

theorem coarseTrajectoryGoodPrefix_aux_moment (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    PosteriorExpMoment prior (s+3*h) (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)) ϑ (16*d1) :=
  (hg.aux k hk a).2

theorem coarseTrajectoryGoodPrefix_aux_certificates (heps : 0<eps) (hepsL : eps≤L)
    (k : Fin J) (hk : k.val<m) (a : HullIndex J) :
    AuxMomentCert prior s (Real.exp (3*h)) L z (coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)) :=
  (hg.aux k hk a).1

end SqrtDiffusion.RhoStar.ExpG
