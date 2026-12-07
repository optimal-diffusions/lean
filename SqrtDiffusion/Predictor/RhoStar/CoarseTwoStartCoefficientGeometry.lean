import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartContinuationRebase
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecantReal
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecant
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordDerivative
import SqrtDiffusion.Predictor.RhoStar.CoarseHullReal
import SqrtDiffusion.Predictor.RhoStar.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoStar.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoStar.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoStar.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoStar.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoStar.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoStar.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoStar.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoStar.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoStar.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChordMoments
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartChord
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovariance
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCoefficientGeometry
import SqrtDiffusion.Predictor.RhoStar.Basic
import SqrtDiffusion.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! Weighted differences of the literal coefficient arrays control their physical complex points.
No analyticity or coefficient bound is assumed in these finite geometric estimates. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.RhoStar
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoStarOK J cρ]

/-- Finite weighted difference of the actual panel/mode arrays, without auxiliary scaling. -/
def coarseCoefficientGap (d0 d1 : Fin J → Fin J → EuclideanSpace ℝ ι) : ℝ :=
  ∑ j : Fin J, ∑ r : Fin J, (rhoJ cρ J)^r.val * ‖d1 j r-d0 j r‖

theorem coarseCoefficientGap_nonneg (d0 d1 : Fin J → Fin J → EuclideanSpace ℝ ι) :
    0 ≤ coarseCoefficientGap cρ d0 d1 := by
  unfold coarseCoefficientGap
  positivity

/-- On every original filled ellipse each integrated basis costs at most h rho^r. -/
theorem norm_integratedChebyshevBasis_le_step (s : ℝ) {h : ℝ} (hh : 0<h)
    (q j r : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖integratedChebyshevBasis J s h q j r u‖ ≤ h*(rhoJ cρ J)^r.val := by
  obtain ⟨w,hw,hwh,hl,hr,_,_,_,ha⟩ := panel_displacement s hh
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have hm : max (directCoarseEndpoint J s h q.succ-directCoarseEndpoint J s h q.castSucc)
      ‖u-(directCoarseEndpoint J s h q.castSucc:ℂ)‖ ≤ h := by
    apply max_le
    · rw [hl,hr]; linarith
    · linarith
  exact (norm_integratedChebyshevBasis_le s hh (rhoJ_ge_one cρ J) q j r hu).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring))

/-- Actual integrated differences are controlled by the finite weighted coefficient gap. -/
theorem norm_hullDisplacement_sub_le (s : ℝ) {h : ℝ} (hh : 0<h) (q : Fin J)
    (d0 d1 : Fin J → Fin J → EuclideanSpace ℝ ι) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖hullDisplacement J s h q d1 u-hullDisplacement J s h q d0 u‖ ≤
      h*coarseCoefficientGap cρ d0 d1 := by
  rw [hullDisplacement_sub]
  unfold hullDisplacement coarseCoefficientGap
  calc
    _ ≤ ∑ j : Fin J, ∑ r : Fin J,
        ‖integratedChebyshevBasis J s h q j r u • realEuclideanComplexification (d1 j r-d0 j r)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j : Fin J, ∑ r : Fin J, (h*(rhoJ cρ J)^r.val)*‖d1 j r-d0 j r‖ := by
      apply Finset.sum_le_sum; intro j _
      apply Finset.sum_le_sum; intro r _
      rw [norm_smul,realEuclideanComplexification.norm_map]
      exact mul_le_mul_of_nonneg_right (norm_integratedChebyshevBasis_le_step cρ s hh q j r hu) (norm_nonneg _)
    _ = _ := by simp only [Finset.mul_sum]; congr 1; ext j; congr 1; ext r; ring

/-- The Euler multiplier increment retains its small step factor on the original ellipse. -/
theorem coarseHull_scale_sub_one_le (s : ℝ) {h : ℝ} (hh : 0<h) (h3 : 3*h≤Real.log 2)
    (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖Complex.exp (u-(s:ℂ))-1‖ ≤ 3*h := by
  obtain ⟨_,_,_,_,_,_,_,hs,_⟩ := panel_displacement s hh
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  have he := Complex.norm_exp_sub_one_le (x := u-(s:ℂ)) (by linarith [Real.log_two_lt_d9])
  exact he.trans (by linarith)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The literal complex point difference includes both the starting position and cached mean. -/
theorem coarsePicardComplexPoint_difference_le (hJ : 2≤J) (s : ℝ) {h : ℝ}
    (hh : 0<h) (h3 : 3*h≤Real.log 2) (x0 x1 : EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarsePicardComplexPoint prior hJ s h x1 n q u-coarsePicardComplexPoint prior hJ s h x0 n q u‖ ≤
      ‖x1-x0‖+3*h*‖Channel.posteriorMean prior s x1-Channel.posteriorMean prior s x0‖+
        h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h x0 n)
          (coarsePriorCoefficient prior hJ s h x1 n) := by
  have he : coarsePicardComplexPoint prior hJ s h x1 n q u-coarsePicardComplexPoint prior hJ s h x0 n q u =
      realEuclideanComplexification (x1-x0)+
        (Complex.exp (u-(s:ℂ))-1) • realEuclideanComplexification
          (Channel.posteriorMean prior s x1-Channel.posteriorMean prior s x0)+
        (hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x1 n) u-
          hullDisplacement J s h q (coarsePriorCoefficient prior hJ s h x0 n) u) := by
    simp only [coarsePicardComplexPoint,hullComplexPoint,map_sub]
    module
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_hullDisplacement_sub_le cρ s hh q _ _ hu))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_of_eq (realEuclideanComplexification.norm_map _)
  · rw [norm_smul,realEuclideanComplexification.norm_map]
    exact mul_le_mul_of_nonneg_right (coarseHull_scale_sub_one_le cρ s hh h3 q hu) (norm_nonneg _)

end SqrtDiffusion.RhoStar
