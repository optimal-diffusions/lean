import SqrtDiffusion.Algorithm.Execution.ExactCoarseContraction
import SqrtDiffusion.Algorithm.Execution.CoarseStartupResidual
import SqrtDiffusion.Parameters.DirectCoarseResidualBudget

/-! # Actual direct coarse panel and startup residual at the source epsilon

The numerical bounds are derived from the constants-only choice. The actual
finite prefix is retained. Global a.e. and returned-record assembly are separate.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Parameters.ExactSchedule
open Posterior Predictor Algorithm.Execution
variable {c : Constants} {data : ProblemData} (p : ExactSchedule c data)
variable {Cstar h : ℝ} (hc : DirectCoarseResidualCalibration c Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC)
include hc hlo hhi

theorem directResidual_startup_radius :
    directCoarseStartup p.common.J h≤eulerTiltCommonRadius (1/32)/(16*p.common.d1) := by
  have hh : 0<h := p.hF_pos.trans_le hlo
  have h1 : h≤1 := hhi.trans p.hC_lt_one.le
  have hd := p.common.d1_pos
  have hb := p.common.directResidual_radius_budget hc
  apply (le_div_iff₀ (by positivity : 0<16*p.common.d1)).2
  calc _ = h*(16*p.common.d1/(2:ℝ)^p.common.J) := by unfold directCoarseStartup; ring
       _ ≤1*(16*p.common.d1/(2:ℝ)^p.common.J) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
       _ ≤_ := by simpa using hb

theorem directResidual_final_panel_budget :
    105*(p.common.J:ℝ)*coarseTrajectoryFieldBound p.common.J p.common.L2 (p.tolerance h)/
      (26/25:ℝ)^p.common.J≤p.epsilon h/4 := by
  have hL := p.common.L2_pos
  have hD := p.common.d1_pos
  have hM : coarseTrajectoryFieldBound p.common.J p.common.L2 (p.tolerance h)≤
      128*Real.sqrt (6*interpolationRemainderConstant 2)*(p.common.J:ℝ)^2*Real.sqrt p.common.d1 := by
    unfold coarseTrajectoryFieldBound
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    exact (div_le_iff₀ hL).mpr (by simpa [mul_comm] using p.coarseTrajectory_tolerance_upper hlo)
  calc _ ≤105*(p.common.J:ℝ)*
            (128*Real.sqrt (6*interpolationRemainderConstant 2)*(p.common.J:ℝ)^2*Real.sqrt p.common.d1)/
              (26/25:ℝ)^p.common.J :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity)
       _ = directCoarseResidualPrefactor*(p.common.J:ℝ)^3*Real.sqrt p.common.d1/
            (26/25:ℝ)^p.common.J := by unfold directCoarseResidualPrefactor; ring
       _ ≤1/(4*p.common.L2^2) := p.common.directResidual_panel_budget hc
       _ = (1/p.common.L2^2)/4 := by ring
       _ ≤_ := div_le_div_of_nonneg_right (p.directResidual_epsilon_lower hlo hhi) (by norm_num)

theorem directResidual_final_startup_budget :
    coarseStartupMeanConstant*directCoarseStartup p.common.J h*(16*p.common.d1)*
      Real.sqrt (16*p.common.d1)≤p.epsilon h/4 := by
  have hh : 0<h := p.hF_pos.trans_le hlo
  have h1 : h≤1 := hhi.trans p.hC_lt_one.le
  have hD := p.common.d1_pos
  have hC := coarseStartupMeanConstant_pos
  have hs : Real.sqrt (16*p.common.d1)=4*Real.sqrt p.common.d1 := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤16)]
    rw [show (16:ℝ)=(4:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]
  rw [hs]
  calc _ = h*(64*coarseStartupMeanConstant*p.common.d1*Real.sqrt p.common.d1/(2:ℝ)^p.common.J) :=
            by unfold directCoarseStartup; ring
       _ ≤1*(64*coarseStartupMeanConstant*p.common.d1*Real.sqrt p.common.d1/(2:ℝ)^p.common.J) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
       _ ≤1/(4*p.common.L2^2) := by simpa using p.common.directResidual_startup_budget hc
       _ = (1/p.common.L2^2)/4 := by ring
       _ ≤_ := div_le_div_of_nonneg_right (p.directResidual_epsilon_lower hlo hhi) (by norm_num)

end SqrtDiffusion.Parameters.ExactSchedule
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {c : Constants} {data : ProblemData} {H : Type*}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (hc : DirectCoarseResidualCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC) (w : H)
variable (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs p.common.J w)
include hc hC hlo hhi hg

/-- The closed-panel derivative witness accompanies the derived actual source residual. -/
theorem exactCoarseTrajectory_panel_residual (q : Fin p.common.J) {u : ℝ}
    (hu : u∈directCoarsePanel p.common.J s h q) :
    HasDerivWithinAt (fun t => canonicalCoarsePicard prior p.common.two_le_J s h p.common.J t (z w))
      (coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u)
      (directCoarsePanel p.common.J s h q) u ∧
    ‖coarseCanonicalPanelDerivative prior p.common.two_le_J s h (z w) p.common.J q u-
      Channel.posteriorMean prior u (canonicalCoarsePicard prior p.common.two_le_J s h p.common.J u (z w))‖≤
      p.epsilon h/4 := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi
  refine ⟨hasDerivWithinAt_canonicalCoarsePicard_panel prior p.common.two_le_J s h (z w)
    hp.step_pos p.common.J (by have := p.common.two_le_J; omega) q hu,?_⟩
  exact (coarseTrajectory_final_panel_residual prior p.common.two_le_J s h Cstar _ _ _ _
    z g0 g1 gs w p.common.J hg hp h3 hC heps hepsL rfl q hu).trans
      (p.directResidual_final_panel_budget hc hlo hhi)

/-- The entire positive-length startup has its actual derivative and epsilon residual. -/
theorem exactCoarseTrajectory_startup_residual {u : ℝ}
    (hu : u∈directCoarseStartupInterval p.common.J s h) :
    HasDerivWithinAt (fun t => canonicalCoarsePicard prior p.common.two_le_J s h p.common.J t (z w))
      (Real.exp (u-s) • Channel.posteriorMean prior s (z w))
      (directCoarseStartupInterval p.common.J s h) u ∧
    ‖Real.exp (u-s) • Channel.posteriorMean prior s (z w)-Channel.posteriorMean prior u
      (canonicalCoarsePicard prior p.common.two_le_J s h p.common.J u (z w))‖≤p.epsilon h/4 := by
  have hp := (exactCoarseTrajectory_source_guards p Cstar h hc.1 hC hlo hhi).1
  have hh : 0<h := hp.step_pos
  have hD : 1≤16*p.common.d1 := by linarith [p.common.one_lt_d1]
  refine ⟨hasDerivWithinAt_canonicalCoarsePicard_startup prior p.common.two_le_J s h (z w)
    hh p.common.J hu,?_⟩
  exact (canonicalCoarsePicard_startup_residual prior p.common.two_le_J s h (z w) hh hD
    hg.2.2.1 (p.directResidual_startup_radius hc hlo hhi) p.common.J hu).trans
      (p.directResidual_final_startup_budget hc hlo hhi)

end SqrtDiffusion.Algorithm.Execution
