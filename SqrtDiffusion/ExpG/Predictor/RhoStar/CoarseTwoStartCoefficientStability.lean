import SqrtDiffusion.Predictor.RhoStar.CoarseTwoStartCoefficientStability
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Algorithm.Execution.EulerNominalCertificates
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryTiltBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartCovarianceBudget
import SqrtDiffusion.ExpG.Parameters.CoarseTwoStartOffsetBudget
import SqrtDiffusion.ExpG.Posterior.ConvexResidualMoment
import SqrtDiffusion.ExpG.Posterior.HellingerCommonCentre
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChord
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChordDerivative
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartChordMoments
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCoefficientRecurrence
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCommonCentre
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartContinuationRebase
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCovariance
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCovarianceCore
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartCrossDisplacement
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartMomentInputs
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetControl
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetData
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartOffsetStartup
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartResidualMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecant
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecantReal
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartSecondMoment
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! Finite collision-conditioned coefficient stability under the original numerical regime.
The range n<=m+1 is mathematical; no additional row execution or test is asserted. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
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


/-- Explicit solution of the actual finite weighted recurrence, starting from the true zero row. -/
theorem coarseTwoStart_coefficient_gap_geometric (hp : MemLp id 2 prior)
    (n : ℕ) (hn : n≤m+1) :
    coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
      (coarsePriorCoefficient prior hJ s h (z true) n) ≤
      coarseCoefficientForcing J h L*‖z true-z false‖*
        ∑ j∈Finset.range n, (coarseCoefficientFeedback J h L)^j := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  induction n with
  | zero => simp [coarsePriorCoefficient,coarseCoefficientGap]
  | succ n ih =>
    have hstep := coarseTwoStart_coefficient_gap_recurrence cρ prior hJ s h Cstar eps L b d1 z m
      hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n (by omega) hp
    have hprev := ih (by omega)
    have he : (J:ℝ)^2*(54*(768*L*((6+9216*h*L)*‖z true-z false‖+
        4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
          (coarsePriorCoefficient prior hJ s h (z true) n)))) =
        coarseCoefficientForcing J h L*‖z true-z false‖+
          coarseCoefficientFeedback J h L*
            coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
              (coarsePriorCoefficient prior hJ s h (z true) n) := by
      unfold coarseCoefficientForcing coarseCoefficientFeedback
      ring
    rw [he] at hstep
    calc
      _ ≤ coarseCoefficientForcing J h L*‖z true-z false‖+
          coarseCoefficientFeedback J h L*
            coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
              (coarsePriorCoefficient prior hJ s h (z true) n) := hstep
      _ ≤ coarseCoefficientForcing J h L*‖z true-z false‖+
          coarseCoefficientFeedback J h L*
            (coarseCoefficientForcing J h L*‖z true-z false‖*
              ∑ j∈Finset.range n, (coarseCoefficientFeedback J h L)^j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hprev p.coefficient_feedback_nonneg)
      _ = _ := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero,pow_succ',←Finset.mul_sum]
        ring

/-- Uniform finite coefficient stability is proved using the source-paid feedback, not assumed. -/
theorem coarseTwoStart_coefficient_gap_stable (hp : MemLp id 2 prior)
    (n : ℕ) (hn : n≤m+1) :
    coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
      (coarsePriorCoefficient prior hJ s h (z true) n) ≤
      580608*(J:ℝ)^2*L*‖z true-z false‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hq0 := p.coefficient_feedback_nonneg
  have hq := p.coefficient_feedback_le_half hC
  have hsum := geom_sum_range_le_one_div_one_sub hq0 (by linarith : coarseCoefficientFeedback J h L<1) n
  have hsum2 : (∑ j∈Finset.range n, (coarseCoefficientFeedback J h L)^j)≤2 :=
    hsum.trans ((div_le_iff₀ (by linarith : 0<1-coarseCoefficientFeedback J h L)).2 (by linarith))
  have hA := p.coefficient_forcing_nonneg
  calc
    _ ≤ coarseCoefficientForcing J h L*‖z true-z false‖*
        ∑ j∈Finset.range n, (coarseCoefficientFeedback J h L)^j :=
      coarseTwoStart_coefficient_gap_geometric cρ prior hJ s h Cstar eps L b d1 z m
        hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n hn
    _ ≤ (290304*(J:ℝ)^2*L)*‖z true-z false‖*2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (p.coefficient_forcing_le hC) (norm_nonneg _)) hsum2
        (Finset.sum_nonneg fun j _ => pow_nonneg hq0 j) (by have := p.tolerance_pos; positivity)
    _ = _ := by ring

/-- Every actual successor mode has a dimension-free uniform coefficient secant.
The conclusion remains collision-conditioned, including the mathematical n=m successor. -/
theorem coarseTwoStart_coefficient_stable (hp : MemLp id 2 prior)
    (n : ℕ) (hn : n≤m) (q r : Fin J) :
    (rhoJ cρ J)^r.val *
      ‖coarsePriorCoefficient prior hJ s h (z true) (n+1) q r-
        coarsePriorCoefficient prior hJ s h (z false) (n+1) q r‖ ≤
      331776*L*‖z true-z false‖ := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hh := p.step_pos
  have hL := p.tolerance_pos
  have hgap := coarseTwoStart_coefficient_gap_stable cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n (by omega)
  have hsmall : 4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
      (coarsePriorCoefficient prior hJ s h (z true) n) ≤ ‖z true-z false‖ := by
    have hpaid := mul_le_mul_of_nonneg_right (p.coefficient_sum_step_margin hC) (norm_nonneg (z true-z false))
    have hg := mul_le_mul_of_nonneg_left hgap (by positivity : 0≤4*h)
    nlinarith
  have hb := p.coefficient_hL_margin hC
  have hb' := mul_le_mul_of_nonneg_right (show 6+9216*h*L≤7 by linarith) (norm_nonneg (z true-z false))
  have hsum : (6+9216*h*L)*‖z true-z false‖+
      4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
        (coarsePriorCoefficient prior hJ s h (z true) n) ≤ 8*‖z true-z false‖ := by linarith
  calc
    _ ≤ 54*(768*L*((6+9216*h*L)*‖z true-z false‖+
        4*h*coarseCoefficientGap cρ (coarsePriorCoefficient prior hJ s h (z false) n)
          (coarsePriorCoefficient prior hJ s h (z true) n))) :=
      coarseTwoStart_coefficient_difference cρ prior hJ s h Cstar eps L b d1 z m
        hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp r
    _ ≤ 54*(768*L*(8*‖z true-z false‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by norm_num)
    _ = _ := by ring

end SqrtDiffusion.RhoStar.ExpG

