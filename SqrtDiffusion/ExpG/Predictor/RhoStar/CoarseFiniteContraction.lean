import SqrtDiffusion.Predictor.RhoStar.CoarseFiniteContraction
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseComplexCorrection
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
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoRowSecant
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartComparison
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartHull
import SqrtDiffusion.ExpG.Predictor.RhoStar.CoarseTwoStartVertexCertificates
import SqrtDiffusion.ExpG.Predictor.RhoStar.RhoGood

set_option linter.unusedSectionVars false

/-! # Source-quarter contraction of the actual finite certified Picard prefix

Only input rows through m are certified. The next mathematical update m+1
is defined from row m; it is not an additional executed row beyond J.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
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
variable (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)

variable (Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- One step of the actual recurrence under a previous point-difference bound.
The source induction below derives this helper's bound; it is not a final input. -/
theorem coarseTrajectory_twoRow_update_bound (hm : m≤J) (rows : Bool → ℕ)
    (hrows : ∀ side,rows side≤m) {S : ℝ} (hS : 0≤S)
    (hprevious : ∀ j : Fin J, ∀ v∈panelEllipse (directCoarseEndpoint J s h j.castSucc)
      (directCoarseEndpoint J s h j.succ) (rhoJ cρ J),
      ‖coarsePicardComplexPoint prior hJ s h z (rows true) j v-
        coarsePicardComplexPoint prior hJ s h z (rows false) j v‖≤S)
    (q : Fin J) {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarsePicardComplexPoint prior hJ s h z (rows true+1) q u-
      coarsePicardComplexPoint prior hJ s h z (rows false+1) q u‖≤(1/4:ℝ)*S := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  let F := fun side j => coarseHullField cρ prior J s h Cstar z
    (coarsePriorCoefficient prior hJ s h z (rows side)) j
  have hF (j : Fin J) : AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h j.castSucc)
      (directCoarseEndpoint J s h j.succ) (rhoJ cρ J) (7584*L*S)
      (fun v => F true j v-F false j v) := by
    obtain ⟨U0,hU0,hd0,hsub0,_⟩ := coarseTrajectory_prefix_analytic cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm (rows false) (hrows false) j
    obtain ⟨U1,hU1,hd1,hsub1,_⟩ := coarseTrajectory_prefix_analytic cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm (rows true) (hrows true) j
    apply AnalyticOnBernsteinEllipse.of_filled_bound (rhoJ_ge_one cρ J)
      (hU0.inter hU1) ((hd1.mono inter_subset_right).sub (hd0.mono inter_subset_left))
      (fun v hv => ⟨hsub0 hv,hsub1 hv⟩)
    intro v hv
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hv
    exact (coarseTwoRow_field_secant cρ prior hJ s h Cstar eps L b d1 z m
      hg p h3 hC heps hepsL hm rows hrows j v hv).trans
      (mul_le_mul_of_nonneg_left (hprevious j v hv) (by have := p.tolerance_pos; positivity))
  have hnode (j : Fin J) (r : Fin J) :
      (fun v => F true j v-F false j v)
        (lobattoNode J hJ (directCoarseEndpoint J s h j.castSucc) (directCoarseEndpoint J s h j.succ) r : ℂ)=
      (coarseFieldSamplesComplex prior hJ s h z (rows true)-
        coarseFieldSamplesComplex prior hJ s h z (rows false)) j r := by
    simp only [F,Pi.sub_apply]
    rw [coarseHullField_node_eq_samples cρ prior hJ s h z Cstar p.step_pos h3 hC,
      coarseHullField_node_eq_samples cρ prior hJ s h z Cstar p.step_pos h3 hC]
  have hi := norm_coarseNodalIntegralC_le_of_panel_analytic cρ hJ s p.step_pos
    (coarseFieldSamplesComplex prior hJ s h z (rows true)-
      coarseFieldSamplesComplex prior hJ s h z (rows false))
    (fun j v => F true j v-F false j v) q (fun j _ => hF j) (fun j _ => hnode j) hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  rw [coarsePicardComplexPoint_succ_sub prior hJ s h z p.step_pos]
  calc _ ≤ 216*(J:ℝ)*(7584*L*S)*(2*h) := hi.trans
          (mul_le_mul_of_nonneg_left (by linarith : ‖u-(s:ℂ)‖≤2*h)
            (by have := p.tolerance_pos; positivity))
       _ = (13105152*(J:ℝ)*h*L)*S/4 := by ring
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right p.twoRowContraction_margin hS]

/-- The first mathematical update uses only the row-zero family, even when m=0. -/
theorem coarseTrajectory_first_update_bound (hm : m≤J) (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J)) :
    ‖coarsePicardComplexPoint prior hJ s h z 1 q u-
      coarsePicardComplexPoint prior hJ s h z 0 q u‖≤coarseContractionFirstBound (J := J) h b L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hf (j : Fin J) := coarseTrajectory_prefix_analytic cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm 0 (Nat.zero_le _) j
  have hi := norm_coarseNodalIntegralC_le_of_panel_analytic cρ hJ s p.step_pos
    (coarseFieldSamplesComplex prior hJ s h z 0)
    (fun j => coarseHullField cρ prior J s h Cstar z (coarsePriorCoefficient prior hJ s h z 0) j) q
    (fun j _ => hf j) (fun j _ r => coarseHullField_node_eq_samples cρ prior hJ s h z Cstar p.step_pos h3 hC 0 j r) hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s p.step_pos h3
    (rhoJ_ge_one cρ J) (rhoJ_le_21_20 cρ J) q hu
  rw [coarsePicardComplexPoint_eq_correction prior hJ s h z p.step_pos,
    coarsePicardComplexPoint_eq_correction prior hJ s h z p.step_pos]
  simp only [coarseCorrectionComplex,add_zero,add_sub_cancel_left]
  calc _ ≤ 216*(J:ℝ)*coarseTrajectoryFieldBound J b L*(2*h) := hi.trans
          (mul_le_mul_of_nonneg_left (by linarith : ‖u-(s:ℂ)‖≤2*h)
            (by unfold coarseTrajectoryFieldBound; positivity))
       _ = _ := by unfold coarseContractionFirstBound; ring

/-- The genuine source-quarter contraction for every finite certified input row.
The update m+1 is a mathematical value, not an additional executed row beyond J. -/
theorem coarseTrajectory_prefix_contraction (hm : m≤J) :
    ∀ k : ℕ,k≤m → ∀ q : Fin J,∀ u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (rhoJ cρ J),
      ‖coarsePicardComplexPoint prior hJ s h z (k+1) q u-
        coarsePicardComplexPoint prior hJ s h z k q u‖≤
        (1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  intro k
  induction k with
  | zero =>
    intro _ q u hu
    simpa only [pow_zero,one_mul] using coarseTrajectory_first_update_bound cρ prior hJ s h Cstar eps L b d1
      z m hg p h3 hC heps hepsL hm q hu
  | succ k ih =>
    intro hk q u hu
    let rows : Bool → ℕ := fun side => if side then k+1 else k
    have hrows : ∀ side,rows side≤m := by intro side; cases side <;> dsimp [rows] <;> omega
    have hnonneg : 0≤(1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L := by
      unfold coarseContractionFirstBound coarseTrajectoryFieldBound
      have := p.step_pos
      positivity
    have hh := coarseTrajectory_twoRow_update_bound cρ prior hJ s h Cstar eps L b d1 z m
      hg p h3 hC heps hepsL hm rows hrows hnonneg (fun j v hv => ih (by omega) j v hv) q hu
    calc _ ≤ (1/4:ℝ)*((1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L) := by
           simpa only [rows,ite_true,Bool.false_eq_true,ite_false] using hh
         _ = _ := by rw [pow_succ]; ring

/-- Real-panel contraction is about the original canonical iterates, not a new recursion. -/
theorem coarseTrajectory_prefix_contraction_real (hm : m≤J) (k : ℕ) (hk : k≤m)
    (q : Fin J) {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    ‖canonicalCoarsePicard prior hJ s h (k+1) t z-canonicalCoarsePicard prior hJ s h k t z‖≤
      (1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L := by
  have hθpos : 0 < ϑ := p.theta_pos
  have hθle : ϑ ≤ 1 / 32 := p.theta_hi
  have hu := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q))
    (rhoJ_ge_one cρ J) ht
  have hh := coarseTrajectory_prefix_contraction cρ prior hJ s h Cstar eps L b d1 z m
    hg p h3 hC heps hepsL hm k hk q (t:ℂ) hu
  rw [coarsePicardComplexPoint_real prior hJ s h p.step_pos _ _ _ ht,
    coarsePicardComplexPoint_real prior hJ s h p.step_pos _ _ _ ht,←map_sub,
    realEuclideanComplexification.norm_map] at hh
  exact hh

end SqrtDiffusion.RhoStar.ExpG

