import SqrtDiffusion.Posterior.DirectComputedHull.Package
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Guards
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.RealMoment
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Startup
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-!
# Packaged computed-neighborhood bounds at the direct coarse parameter scale (T5 item 3, part 12)

`lem:computed-neighborhood`, direct coarse construction, with the guards `hc`, `heps` discharged from the
constants-only structure `CoarseTrajectoryScale` and the cache margin `h² E_c² ≤ b^{-3}`:

* the filled ellipse `E_ρ(I_q)` lies in the derived open domain, the continuation `ζ̂` is holomorphic there;
* `ζ` is `AnalyticOnBernsteinEllipse` with bound `2 √(128 C(2) Q (12 L))`;
* `|C_u(Z_u)|_F ≤ 632 · 12 L` and `∫ ‖Ĥ_u - 1‖² ≤ 64 C(2) Q` on the ellipse;
* real times: `eq:exp-moment` at the computed candidate (given the displacement bound of the hull part).

Inputs that stay explicit: the computed tests `hT` (`PositiveTrajectoryTested` at the computed auxiliary
points with `(12 L, 16 d1, Q, δ)`, `δ ≤ coarseTrajectoryDelta`), the cache error `‖m̂ - m_s(z)‖ ≤ E_c` with the
margin `h² E_c² ≤ b^{-3}`, and `32 ≤ C_*`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior SqrtDiffusion.Parameters Predictor

variable {ϑ : ℝ}
variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]

/-- Real-time exponential moment at the computed candidate at the parameter scale (exponent `ϑ/90`). -/
theorem directComputed_real_exp_moment_of_scale {J : ℕ} {b d1 h L Cstar : ℝ}
    (p : CoarseTrajectoryScale ϑ J b d1 h L Cstar) (hJ : J ≠ 0) {ρ : ℝ} (hC : 32 ≤ Cstar)
    (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (q : Fin J) {s t : ℝ} (ht : t ∈ directCoarsePanel J s h q)
    {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι} {δ Ec δh : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ coarseTrajectoryDelta J b h L Cstar)
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEc : h ^ 2 * Ec ^ 2 ≤ 1 / b ^ 3) (hdisp : ‖hullRealDisplacement J s h d q t‖ ≤ δh) :
    PosteriorExpMoment prior t
      (Predictor.directEulerCurve s z mhat t + hullRealDisplacement J s h d q t) ((ϑ/90))
      (3 * (((2*ϑ/15)) * (1 / 2 * Ec ^ 2) + Real.log 4 +
        retainedTrajCCBudget ϑ (12 * L) (16 * d1) (coarseTrajectoryQ J b) δ Ec) + (Ec + δh) ^ 2) :=
  directComputed_real_exp_moment hJ p.step_pos p.computed_three_h_le_log_two hC hρ hρ' q ht hT hmhat
    (p.computed_tilt_guard hδ0 hδ hEc) hdisp

end SqrtDiffusion.RhoJ.ExpG
