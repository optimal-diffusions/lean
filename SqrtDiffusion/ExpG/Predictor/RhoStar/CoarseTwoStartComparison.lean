import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Pairwise bounds for the actual combined old-row family -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.RhoStar.ExpG
export SqrtDiffusion.RhoJ.ExpG (CoarseTrajectoryScale)
open SqrtDiffusion.RhoStar
variable {ϑ : ℝ}
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : Bool → EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : ∀ i, RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 (z i) m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z false)=
  coarseAuxiliarySegment cρ prior hJ s h Cstar (k0,a) θ (z true))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision

theorem coarseTwoStart_pair_hellinger (n : ℕ) (hn : n≤m)
    (i j : Bool × Option (HullIndex J)) :
    squaredHellinger (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n j)≤25/b := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hcol := coarseAuxiliary_collision_hellinger cρ prior hJ s h Cstar eps L b d1 (z false) (z true) m (hg false) (hg true) p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision
  have hθsq : θ^2≤1 := by nlinarith [hθ.1,hθ.2]
  have hcol' : squaredHellinger (Channel.posterior prior s (z false))
      (Channel.posterior prior s (z true))≤1/b := by
    calc _ ≤ θ^2/(3*b^2) := hcol.1.trans hcol.2.1
         _ ≤ 1/(3*b^2) := div_le_div_of_nonneg_right hθsq (by positivity)
         _ ≤ 1/b := div_le_div_of_nonneg_left (by norm_num) p.b_pos (by nlinarith [p.large])
  have hstart (i j : Bool) : squaredHellinger (Channel.posterior prior s (z i))
      (Channel.posterior prior s (z j))≤1/b := by
    cases i <;> cases j
    · simpa using (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)
    · exact hcol'
    · simpa only [squaredHellinger_comm] using hcol'
    · simpa using (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)
  have hown (i : Bool × Option (HullIndex J)) :=
    coarseHullVertex_hellinger cρ prior hJ s h Cstar eps L b d1 (z i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have ht := sqrt_squaredHellinger_le_two_own_start
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
    (Channel.posterior prior s (z i.1))
    (Channel.posterior prior s (z j.1))
    (coarseTwoStartLaw cρ prior hJ s h Cstar z n j)
    (hown i) (hown j) (hstart i.1 j.1)
  have hs : Real.sqrt (4/b)=2*Real.sqrt (1/b) := by
    rw [show (4:ℝ)/b=4*(1/b) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    rw [show Real.sqrt (4:ℝ)=2 by
      convert Real.sqrt_sq (by norm_num : (0:ℝ)≤2) using 1; norm_num]
  rw [hs] at ht
  have hh : Real.sqrt (squaredHellinger (coarseTwoStartLaw cρ prior hJ s h Cstar z n i)
      (coarseTwoStartLaw cρ prior hJ s h Cstar z n j))≤5*Real.sqrt (1/b) := by linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (squaredHellinger_nonneg _ _),mul_pow,
    Real.sq_sqrt (div_nonneg (by norm_num : (0:ℝ)≤1) p.b_pos.le)] at hsq
  convert hsq using 1; ring

theorem coarseTwoStart_pair_mean (n : ℕ) (hn : n≤m)
    (i j : Bool × Option (HullIndex J)) :
    ‖(∫ y, Real.exp s • y ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n i)-
      (∫ y, Real.exp s • y ∂coarseTwoStartLaw cρ prior hJ s h Cstar z n j)‖≤Real.sqrt (12*L) := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hc (i : Bool × Option (HullIndex J)) :=
    coarseHullVertex_signal_covariance cρ prior hJ s h Cstar eps L b d1 (z i.1) m (hg i.1) p h3 hC heps hepsL hm n hn i.2
  have hi (i : Bool × Option (HullIndex J)) :
      MemLp (fun y => Real.exp s • y) 2 (coarseTwoStartLaw cρ prior hJ s h Cstar z n i) :=
    memLp_signal_posterior prior s _ _
  have hh := (coarseTwoStart_pair_hellinger cρ prior hJ s h Cstar eps L b d1 z m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn j i).trans p.two_start_pairwise_mean_budget
  have hL : 0≤12*L := mul_nonneg (by norm_num) p.tolerance_pos.le
  have hb := norm_mean_sub_sq_le_hellinger_frobenius (fun y => Real.exp s • y)
    (hi j) (hi i) hL (hc j) (hc i) (hh.trans (by norm_num))
  apply Real.le_sqrt_of_sq_le
  have hhL := mul_le_mul_of_nonneg_right hh hL
  nlinarith

end SqrtDiffusion.RhoStar.ExpG

