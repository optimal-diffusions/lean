import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartContinuationRebase
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecantReal
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecant
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChordDerivative
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHullIdentification
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartHull
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartComparison
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartVertexCertificates
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartFamily
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliaryCollision
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliarySegment
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseInjectivitySuppliers
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCausalDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryClosure
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseFrobeniusCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChordMoments
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartChord
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartDensityIdentification
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetStartup
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetControl
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartOffsetData
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartResidualMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCommonCentre
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartMomentInputs
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartNaturalParameter
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCovariance
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartCovarianceCore
import SqrtDiffusion.Predictor.RhoJ.CoarseTwoStartSecondMoment
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCoefficientGeometry
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! Weighted differences of the literal coefficient arrays control their physical complex points.
No analyticity or coefficient bound is assumed in these finite geometric estimates. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Posterior Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]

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

end SqrtDiffusion.RhoJ
