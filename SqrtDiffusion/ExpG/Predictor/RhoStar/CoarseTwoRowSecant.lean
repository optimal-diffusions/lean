import SqrtDiffusion.Predictor.RhoStar.CoarseTwoRowSecant
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoRowChordControl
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoRowChordControl
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoRowFamily
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Genuine spatial derivatives and secants between two actual old rows

Every chord point is controlled by the combined previous-row family. No
intermediate good-history or collision assumption is introduced.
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
open scoped BigOperators ENNReal RealInnerProductSpace
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (rows : Bool → ℕ) (hrows : ∀ side,rows side≤m)
variable (q : Fin J) (u : ℂ)
variable (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (rhoJ cρ J))
include hg p h3 hC heps hepsL hm hrows hu

/-- Dominated differentiation is established at every real chord point, including endpoints. -/
theorem coarseTwoRow_chord_hasDerivAt (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ => channelComplexTiltMean prior s z
      (coarseTwoRowChordParameter prior hJ s h z rows q t u))
      ((Complex.exp (u-(s:ℂ)))^2 • complexMatrixAction
        (complexCenteredSecondMoment (Channel.posterior prior s z)
          (channelComplexTiltDensity prior s z
            (coarseTwoRowChordParameter prior hJ s h z rows q lam u))
          (fun y => Real.exp s • y))
        (coarsePicardComplexPoint prior hJ s h z (rows true) q u-
          coarsePicardComplexPoint prior hJ s h z (rows false) q u)) lam := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hraw := coarseTwoRow_chord_raw_normalization cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm rows hrows q lam hlam u hu
  have hcov := coarseTwoRow_chord_covariance cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm rows hrows q lam hlam u hu
  have hexp := coarseTwoRow_chord_weighted_exp_integrable cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm rows hrows q lam hlam u hu
  have hd := hasDerivAt_channelComplexTiltMean_spatialAffine_physical prior s z
    (z-Channel.posteriorMean prior s z)
    (coarseTwoRowChordParameter prior hJ s h z rows q lam u)
    (coarsePicardComplexPoint prior hJ s h z (rows true) q u-
      coarsePicardComplexPoint prior hJ s h z (rows false) q u)
    (by positivity : (0:ℝ)<(ϑ/5)) hraw.2 hcov hexp
  have hr := hasDerivAt_complex_local_real_path hd lam
  apply hr.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => by
    dsimp only
    rw [coarseTwoRowChordParameter_affine prior hJ s h z rows q lam t u]

/-- The actual centered fields differ by the actual channel-mean endpoint secant. -/
theorem coarseTwoRow_field_secant :
    ‖coarseHullField cρ prior J s h Cstar z
        (coarsePriorCoefficient prior hJ s h z (rows true)) q u-
      coarseHullField cρ prior J s h Cstar z
        (coarsePriorCoefficient prior hJ s h z (rows false)) q u‖≤
      7584*L*‖coarsePicardComplexPoint prior hJ s h z (rows true) q u-
        coarsePicardComplexPoint prior hJ s h z (rows false) q u‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  let A := coarsePicardComplexPoint prior hJ s h z (rows true) q u-
    coarsePicardComplexPoint prior hJ s h z (rows false) q u
  let f' := fun lam : ℝ => (Complex.exp (u-(s:ℂ)))^2 • complexMatrixAction
    (complexCenteredSecondMoment (Channel.posterior prior s z)
      (channelComplexTiltDensity prior s z
        (coarseTwoRowChordParameter prior hJ s h z rows q lam u))
      (fun y => Real.exp s • y)) A
  have hf (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) :=
    (coarseTwoRow_chord_hasDerivAt cρ prior hJ s h Cstar eps L b d1 z m
      hg p h3 hC heps hepsL hm rows hrows q u hu lam hlam).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hb (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1) : ‖f' lam‖≤7584*L*‖A‖ := by
    have hc := coarseTwoRow_chord_covariance cρ prior hJ s h Cstar eps L b d1 z m
      hg p h3 hC heps hepsL hm rows hrows q lam hlam u hu
    have ha := (norm_complexMatrixAction_le _ A).trans
      (mul_le_mul_of_nonneg_right hc.covariance (norm_nonneg A))
    have hscale := coarseHull_scale_le_two cρ J s h q p.step_pos h3 hu
    dsimp only [f']
    rw [norm_smul,norm_pow]
    calc _ ≤ ‖Complex.exp (u-(s:ℂ))‖^2*(1896*L*‖A‖) :=
            mul_le_mul_of_nonneg_left ha (sq_nonneg _)
         _ ≤ 4*(1896*L*‖A‖) := mul_le_mul_of_nonneg_right
            (by nlinarith [norm_nonneg (Complex.exp (u-(s:ℂ)))])
            (by have := p.tolerance_pos; positivity)
         _ = _ := by ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (convex_Icc (0:ℝ) 1) (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  simp only [sub_zero,norm_one,mul_one] at hh
  have hweight := hullTotalWeight_ne_zero_of_mem_panelEllipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have he : channelComplexTiltMean prior s z
      (coarseTwoRowChordParameter prior hJ s h z rows q 1 u)-
      channelComplexTiltMean prior s z
      (coarseTwoRowChordParameter prior hJ s h z rows q 0 u)=
      coarseHullField cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z (rows true)) q u-
        coarseHullField cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z (rows false)) q u := by
    rw [coarseTwoRowChordParameter_one,coarseTwoRowChordParameter_zero]
    simp only [coarseHullField,channelComplexTiltMean]
    rw [coarseHullCenteredMean_eq_channel cρ prior J s h Cstar z _ q (by omega) p.step_pos (by linarith) u hweight,
      coarseHullCenteredMean_eq_channel cρ prior J s h Cstar z _ q (by omega) p.step_pos (by linarith) u hweight]
    module
  rw [he] at hh
  exact hh

end SqrtDiffusion.RhoStar.ExpG

