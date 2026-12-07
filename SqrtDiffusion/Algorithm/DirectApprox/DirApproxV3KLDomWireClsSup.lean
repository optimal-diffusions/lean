import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireBoundDerived
import SqrtDiffusion.ExpG.Predictor.RhoJ.ScheduleInstance
import SqrtDiffusion.ExpG.Algorithm.DirectApprox.LastCoarseExp

/-!
# Suppliers of the exact-score comparison domination from the certificates `RhoGood` (schedule `eq:schedule`)

`docs/implementation/T5-v3-dom-wire-cls.md`.

Manuscript: `predictor_approximate_scores.tex`, `prop:approximate-exact-counterpart`(a) (domination at the Euler look-ahead point, at
candidate values at real times and at auxiliary points of the exact-score comparison construction, for the restricted measure `μ_s ≤ q_s` of
starting points that carry the certificates of the preceding iterate); `predictor_exact_scores.tex`, `eq:query-domination` and the weight `w(z)`
of the restricted measure of starting points (Appendix "query-distribution control").

* `dirKL_cmp_dom_of_rhoGood`: the three conclusions of `ExpG.rhoJ_comparison_domination_schedule` for `S : DirApproxSchedData` in any dimension
  `ι` (`SchedBridgeData` is `S.sched.schedBridgeData`; its admissibility, the calibration and `32 ≤ C_*` are read from `S`), so that nothing
  about `SchedBridgeData` remains to be supplied.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Predictor
open SqrtDiffusion.RhoJ.ExpG (RhoGood CoarseTrajectoryScale)
universe u

section Cmp

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`prop:approximate-exact-counterpart`(a) for `S : DirApproxSchedData`, in any dimension `ι`**: the conclusions of
`ExpG.rhoJ_comparison_domination_schedule` (Euler look-ahead point `e`, auxiliary points `e^{3/2}`, candidate values `Z^{[k+1],⋆}_u` at real times
`e^{1 + 624 C(2)(C₀+1)⁴}`), from `RhoGood ϑ` at the first `m` rows on a measurable set `T` and `μ ≤ q_s`.  The schedule facts
(admissible `SchedBridgeData` `S.sched.schedBridgeData`, `CoarseTrajectoryCalibration`, `32 ≤ C_*`) are read from `S`; the window is
`h_f ≤ h ≤ h_c`. -/
theorem dirKL_cmp_dom_of_rhoGood {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞) (s : ℝ) {ϑ : ℝ}
    (hθlo : RhoJ.ExpG.thetaLo ≤ ϑ) (hθhi : ϑ ≤ 1 / 32) (m : ℕ) (hm : m ≤ S.J)
    (T : Set (EuclideanSpace ℝ ι)) (hT : MeasurableSet T)
    (hg : ∀ z ∈ T, RhoGood ϑ cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z m)
    (μ : Measure (EuclideanSpace ℝ ι)) (hμ : μ ≤ Channel.outputLaw prior s) :
    (μ.restrict T).map (eulerMap prior s (3 * h)) ≤
      ENNReal.ofReal (Real.exp 1) • Channel.outputLaw prior (s + 3 * h) ∧
    (∀ k : Fin S.J, k.val ≤ m → ∀ a : Posterior.HullIndex S.J, ∀ θ ∈ Icc (0 : ℝ) 1,
      (μ.restrict T).map (RhoJ.coarseAuxiliarySegment cρ prior S.sched.common.two_le_J s h S.X.Cstar (k, a) θ) ≤
        ENNReal.ofReal (Real.exp (3 / 2)) • Channel.outputLaw prior (s + 3 * h)) ∧
    (∀ k : Fin S.J, k.val ≤ m → ∀ u ∈ Icc s (s + h),
      (μ.restrict T).map (canonicalCoarsePicard prior S.sched.common.two_le_J s h (k.val + 1) u) ≤
        ENNReal.ofReal (Real.exp (1 + 624 * interpolationRemainderConstant 2 * (S.c.C0 + 1) ^ 4)) •
          Channel.outputLaw prior u) := by
  have hD := S.sched.schedBridgeData_admissible
  have hcal : CoarseTrajectoryCalibration S.c S.X.Cstar := S.cal.2.1.1
  have hC : 32 ≤ S.X.Cstar := S.X.Cstar_ge
  obtain ⟨hp0, h3, heps, hepsL⟩ := schedBridge_coarse_source_guards S.sched.schedBridgeData S.X.Cstar h hD hcal hC hlo hhi
  have hp := CoarseTrajectoryScale.mk' hp0 hθlo hθhi
  have hh : 0 < h := hp0.step_pos
  obtain ⟨hE, hA, hK⟩ := RhoJ.ExpG.rhoJ_comparison_domination cρ prior hprior S.sched.common.two_le_J s h S.X.Cstar
    (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 hp h3 hC heps hepsL m hm T hT hg μ hμ
  refine ⟨hE, hA, fun k hk u hu => (hK k hk u hu).trans ?_⟩
  refine Measure.le_iff.2 fun B hB => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
  exact exactCoarseCandidate_exponent_le S.sched.schedBridgeData.common hcal.2.1 hh (by linarith [hu.2])

end Cmp

end SqrtDiffusion.Algorithm.DirectApprox
