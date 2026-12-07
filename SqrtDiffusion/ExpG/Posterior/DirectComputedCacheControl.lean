import SqrtDiffusion.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! One-time analytic bounds for the actual direct integrated computed candidate.
Reuses the generic computed-cache Young/common-centre estimates. The family is
all 2J² direct auxiliary points. This is not a holomorphy or residual theorem.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {ϑ : ℝ}
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

variable {prior}

/-- Exact-centre exponential moment needed for subsequent recentering at the real candidate. -/
theorem directComputedDensity_exact_exp_moment {J : ℕ} (hJ : J≠0) (s : ℝ) {h : ℝ}
    (hh : 0<h) (h3 : 3*h≤Real.log 2) {Cstar ρ : ℝ}
    (hC : 32≤Cstar) (hρ : 1≤ρ) (hρ' : ρ≤21/20) (q : Fin J) {u : ℂ}
    (hu : u ∈ Predictor.panelEllipse (Predictor.directCoarseEndpoint J s h q.castSucc)
      (Predictor.directCoarseEndpoint J s h q.succ) ρ)
    (z mhat : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    {L D Q δ Ec : ℝ}
    (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
    (hmhat : ‖mhat-Channel.posteriorMean prior s z‖≤Ec)
    (hc : 64*‖Predictor.hullEulerOffset s h u‖*(retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16/(((4*ϑ/15))*min 1 L)))≤(4*ϑ/15))
    {θ : ℝ} (hθ0 : 0≤θ) (hθ : 3/2*θ+‖Predictor.hullEulerOffset s h u‖≤(4*ϑ/15)) :
    Integrable (fun y => ‖directComputedDensity prior J s h z mhat d q u y‖ *
      Real.exp (θ*channelExpMomentStatistic prior s z y)) (Channel.posterior prior s z) ∧
    (∫ y, ‖directComputedDensity prior J s h z mhat d q u y‖ *
      Real.exp (θ*channelExpMomentStatistic prior s z y) ∂Channel.posterior prior s z) ≤
      Real.exp (θ*(1/2*Ec^2))*(4*Real.exp (retainedTrajCCBudget ϑ L D Q δ Ec)) := by
  obtain ⟨_,hς,_,hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hC0 : 0<Cstar := by linarith
  have hρ0 : 0<ρ := by linarith
  rw [directComputedDensity_eq_likelihood prior hJ s hh hC0 hρ0 q u hς z mhat d]
  exact retainedTrajCC_exp_moment_exact_residual hT hmhat hσ hc hθ0 hθ

end SqrtDiffusion.RhoJ.ExpG

