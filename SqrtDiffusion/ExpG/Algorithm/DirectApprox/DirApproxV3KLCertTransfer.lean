import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCertTransfer
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested

/-! # The exponent-generic record `PositiveTrajectoryTestedExp` as an `ExpG.PositiveTrajectoryTested`

`Algorithm.DirectApprox.PositiveTrajectoryTestedExp θ` (`DirApproxV3KLCertTransfer`) already carries the exponent as a
parameter; `ExpG.PositiveTrajectoryTested θ` adds the range `0 < θ ≤ 1/32` as fields.  The transfer theorem
`dirKL_positiveTested_of_scale` produces the former at every exponent, so the induction of `dirKL_rounds_tested_of_scale`
at the exponent `ϑ` needs no new transfer proof. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior SqrtDiffusion.Algorithm.DirectApprox

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A record at the exponent `θ ∈ (0, 1/32]` of `PositiveTrajectoryTestedExp` is an `ExpG.PositiveTrajectoryTested θ`. -/
theorem _root_.SqrtDiffusion.Algorithm.DirectApprox.PositiveTrajectoryTestedExp.toExpG
    {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior] {θ : ℝ} {s : ℝ}
    {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (h : PositiveTrajectoryTestedExp prior θ s z u x L D Q δ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 32) :
    PositiveTrajectoryTested θ prior s z u x L D Q δ :=
  { theta_pos := hθ, theta_le := hθ1, scale_pos := h.scale_pos, one_le_D := h.one_le_D,
    Q_nonneg := h.Q_nonneg, Q_small := h.Q_small, delta_nonneg := h.delta_nonneg, time_ge := h.time_ge,
    cov_start := h.cov_start, cov_tested := h.cov_tested, exp_start := h.exp_start,
    exp_tested := h.exp_tested, scale := h.scale, disp := h.disp, kl := h.kl }

end SqrtDiffusion.RhoJ.ExpG
