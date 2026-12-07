import SqrtDiffusion.Algorithm.Execution.ExactCoarseTrajectory
import SqrtDiffusion.Algorithm.Execution.CoarseCandidateDensity
import SqrtDiffusion.Parameters.CoarseCandidateDensityBudget

/-! # Paid real-candidate pointwise density bound for the literal source schedule

The data-independent constant depends only on the already fixed C0 and C₂.
This does not yet assert domination of a restricted pushforward measure.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters Predictor
variable {c : Constants} {data : ProblemData}
variable (p : ExactSchedule c data) (Cstar : ℝ)
variable {H : Type*}
variable (prior : Measure (EuclideanSpace ℝ (Fin data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≠ ∞)
variable (s h : ℝ) (z : H → EuclideanSpace ℝ (Fin data.d))
variable (g0 g1 : H → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (gs : H → Fin p.common.J → HullIndex p.common.J → Fin p.common.J → EuclideanSpace ℝ (Fin data.d))
variable (hcal : CoarseTrajectoryCalibration c Cstar) (hC : 32≤Cstar)
variable (hlo : p.hF≤h) (hhi : h≤p.hC)
variable (m : ℕ) (w : H)
variable (hg : ExactCoarseTrajectoryGoodPrefix p Cstar prior s h z g0 g1 gs m w)
include hprior hcal hC hlo hhi hg


/-- Every actual quadratic remainder is paid from the unchanged exact schedule. -/
theorem exactCoarseDensityRemainder_le_one (hm : m≤p.common.J) (n : ℕ)
    (hn : n≤min (m+1) p.common.J) (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    coarseDensityRemainder prior p.common.two_le_J s h n u (z w)≤1 := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact coarseDensityRemainder_le_one prior hprior p.common.two_le_J s h Cstar _ _ _ _
    z g0 g1 gs w m hg hp h3 hC heps hepsL hm n hn u hu

/-- The sharper exact-source logarithmic estimate retains the causal time factor. -/
theorem exactCoarseCandidateDensity_log_time (hm : m≤p.common.J) (k : Fin p.common.J)
    (hk : k.val≤m) (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u)
      (canonicalCoarseJacobian prior p.common.two_le_J s h (k.val+1) u (z w)) (z w) ∧
    0<(canonicalCoarseJacobian prior p.common.two_le_J s h (k.val+1) u (z w)).det ∧
    Real.log (Channel.outputDensity prior s (z w)/
      (Channel.outputDensity prior u (canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u (z w))*
        (canonicalCoarseJacobian prior p.common.two_le_J s h (k.val+1) u (z w)).det))≤
      lebesgueLog (p.common.J-1)*(13*interpolationRemainderConstant 2*
        coarseTrajectoryQ p.common.J p.common.L2/h)*(u-s)+1 := by
  obtain ⟨hp,h3,heps,hepsL⟩ := exactCoarseTrajectory_source_guards p Cstar h hcal hC hlo hhi
  exact coarseCandidateDensity_log prior hprior p.common.two_le_J s h Cstar _ _ _ _
    z g0 g1 gs w m hg hp h3 hC heps hepsL hm k hk u hu

/-- Fixed source constants suffice; no data-dependent scale or calibration is hidden. -/
theorem exactCoarseCandidateDensity_log (hm : m≤p.common.J) (k : Fin p.common.J)
    (hk : k.val≤m) (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    HasFDerivAt (canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u)
      (canonicalCoarseJacobian prior p.common.two_le_J s h (k.val+1) u (z w)) (z w) ∧
    0<(canonicalCoarseJacobian prior p.common.two_le_J s h (k.val+1) u (z w)).det ∧
    Real.log (Channel.outputDensity prior s (z w)/
      (Channel.outputDensity prior u (canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u (z w))*
        (canonicalCoarseJacobian prior p.common.two_le_J s h (k.val+1) u (z w)).det))≤
      1+624*interpolationRemainderConstant 2*(c.C0+1)^4 := by
  have hd := exactCoarseCandidateDensity_log_time p Cstar prior hprior s h z g0 g1 gs
    hcal hC hlo hhi m w hg hm k hk u hu
  have hh := p.hF_pos.trans_le hlo
  have hC2 : 0 ≤ interpolationRemainderConstant 2 := by linarith [one_le_interpolationRemainderConstant_two]
  have hQ : 0≤coarseTrajectoryQ p.common.J p.common.L2 := by
    unfold coarseTrajectoryQ; have := p.common.L2_pos; positivity
  have hcoef : 0≤lebesgueLog (p.common.J-1)*(13*interpolationRemainderConstant 2*
      coarseTrajectoryQ p.common.J p.common.L2/h) := by
    have := lebesgueLog_nonneg (p.common.J-1); positivity
  have htime : lebesgueLog (p.common.J-1)*(13*interpolationRemainderConstant 2*
      coarseTrajectoryQ p.common.J p.common.L2/h)*(u-s)≤
      624*interpolationRemainderConstant 2*(c.C0+1)^4 := by
    calc
      _ ≤ lebesgueLog (p.common.J-1)*(13*interpolationRemainderConstant 2*
          coarseTrajectoryQ p.common.J p.common.L2/h)*h :=
        mul_le_mul_of_nonneg_left (by linarith [hu.2]) hcoef
      _ = lebesgueLog (p.common.J-1)*(13*interpolationRemainderConstant 2*
          coarseTrajectoryQ p.common.J p.common.L2) := by field_simp
      _ ≤ _ := p.common.coarseCandidateDensity_trace_budget hcal.2.1
  exact ⟨hd.1,hd.2.1,hd.2.2.trans (by linarith)⟩

/-- Actual positive density and Jacobian convert the paid logarithmic bound. -/
theorem exactCoarseCandidateDensity_pointwise (hm : m≤p.common.J) (k : Fin p.common.J)
    (hk : k.val≤m) (u : ℝ) (hu : u∈Set.Icc s (s+h)) :
    0<(canonicalCoarseJacobian prior p.common.two_le_J s h (k.val+1) u (z w)).det ∧
    Channel.outputDensity prior s (z w)≤
      Real.exp (1+624*interpolationRemainderConstant 2*(c.C0+1)^4)*
      (Channel.outputDensity prior u (canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u (z w))*
        (canonicalCoarseJacobian prior p.common.two_le_J s h (k.val+1) u (z w)).det) := by
  have hd := (exactCoarseCandidateDensity_log p Cstar prior hprior s h z g0 g1 gs
    hcal hC hlo hhi m w hg hm k hk u hu).2
  have hden := mul_pos (Channel.outputDensity_pos prior u
    (canonicalCoarsePicard prior p.common.two_le_J s h (k.val+1) u (z w))) hd.1
  exact ⟨hd.1,(div_le_iff₀ hden).1 ((Real.log_le_iff_le_exp
    (div_pos (Channel.outputDensity_pos prior s (z w)) hden)).1 hd.2)⟩

end SqrtDiffusion.Algorithm.Execution
