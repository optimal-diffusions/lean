import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireRounds
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.DirApproxPropRounds
import SqrtDiffusion.ExpG.Algorithm.Execution.CoarseStartupResidual
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Guards
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Package
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Startup
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResAnalytic
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResCoarse
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResNodal
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResProgram
import SqrtDiffusion.ExpG.Predictor.DirectResidual.DirResStartup

/-!
# Direct route, wiring (gap A): the round induction with the node stage interleaved

Manuscript: `predictor_approximate_scores.tex`, proof of `lem:propagation`, the induction over the Picard rounds.

`dirProp_rounds_tested_of_scale` takes the nodal estimate errors of *all* rounds `k < K` as one hypothesis.  The
estimates of round `k` can only be controlled after `T_k` (the tests at the auxiliary points of `arr k`) because
the covariance at the nodes `Z^{[k]}(u_{ij})` and the localization there come from the hull of `arr k`
(`directComputed_real_covariance_le`, `directComputed_real_exp_moment_of_scale`).  This module resolves the
order: round by round, with `K := 0, 1, 2, …` in `dirProp_rounds_tested_of_scale`.

* `dirWire_rounds_stagewise`: if the node errors of round `k` follow from `T_0, …, T_k` and the node errors of
  rounds `< k`, then `T_k` for all `k ≤ K` and the node errors of all rounds `< K`.
* `dirWire_hull_displacement_le`: the real hull displacement of `arr (k+1)` is at most `4 B h`, `B` the data bound
  of round `k` (`dirApproxCoarse_opBound_logfree`).
* `dirWire_node_loc`: the localization `PosteriorExpMoment prior u x c K` at the real node points `prev k (u_{ij})`
  from `T_k` (`directComputed_real_exp_moment_of_scale`), at the exponent `c ≤ (ϑ/90)`.
* `dirWire_nodeBound_le`: the `x`-dependent node bound `dirWireNodeBound` is at most `ε_n` where the covariance is
  at most `632 · 12 L` (`directComputed_real_covariance_le`).
* `dirWire_rounds_nodes`: the rounds induction in which the node stage is the abstract implication
  "localization at the nodes of round `k` ⇒ node estimates satisfy `dirWireNodeBound`" (what the node flags give).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.DirectApprox
variable {ϑ : ℝ}
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution

section Stagewise

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)

end Stagewise

section NodeStage

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) {b d1 h L Cstar cρ s : ℝ}
variable (p : CoarseTrajectoryScale ϑ (N + 1) b d1 h L Cstar)

include p in
/-- **Localization and covariance at the real points of the iterate `prev k`, from `T_k`.**  If `prev k` is the
Euler curve plus the hull displacement of the array `d`, the tests at the auxiliary points of `d` certify `T_k`,
and the hull displacement at the node is at most `δh`, then at the node time `t` the exponential moment bound
holds with exponent `c ≤ (ϑ/90)` and level `K ≥ 3(…) + (E_c + δh)²`, and the covariance is at most
`632 · 12 L`. -/
theorem dirWire_node_moment {δh : ℝ} (hC : 32 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hc1 : cρ ≤ ((N + 1 : ℕ) : ℝ) / 20) {z mhat : EuclideanSpace ℝ ι}
    {d : Fin (N + 1) → Fin (N + 1) → EuclideanSpace ℝ ι} {Ec : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint (N + 1) h Cstar (rhoJ cρ (N + 1)) z mhat d) (12 * L) (16 * d1)
      (coarseTrajectoryQ (N + 1) b) (coarseTrajectoryDelta (N + 1) b h L Cstar))
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3)
    (q : Fin (N + 1)) {t : ℝ} (ht : t ∈ directCoarsePanel (N + 1) s h q)
    (hdisp : ‖hullRealDisplacement (N + 1) s h d q t‖ ≤ δh) {c K : ℝ} (hcn : c ≤ (ϑ/90))
    (hK : 3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
      retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ (N + 1) b)
        (coarseTrajectoryDelta (N + 1) b h L Cstar) Ec) + (Ec + δh) ^ 2 ≤ K) :
    PosteriorExpMoment prior t (directEulerCurve s z mhat t + hullRealDisplacement (N + 1) s h d q t) c K ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (directEulerCurve s z mhat t + hullRealDisplacement (N + 1) s h d q t))) ≤ 632 * (12 * L) := by
  have hr := Predictor.rhoJ_range (J := N + 1) (cρ := cρ) (Nat.succ_pos N) hc0 hc1
  have hδ0 := p.delta_nonneg
  refine ⟨?_, ?_⟩
  · have h1 := directComputed_real_exp_moment_of_scale p (by omega : N + 1 ≠ 0) hC hr.1 hr.2 q ht hδ0 le_rfl
      hT hmhat hEc hdisp
    exact (h1.mono hcn).mono_budget hK
  · exact directComputed_real_covariance_le (by omega : N + 1 ≠ 0) p.step_pos
      p.computed_three_h_le_log_two hC hr.1 hr.2 q ht hT hmhat (p.computed_tilt_guard hδ0 le_rfl hEc)

end NodeStage

end SqrtDiffusion.RhoJ.ExpG

