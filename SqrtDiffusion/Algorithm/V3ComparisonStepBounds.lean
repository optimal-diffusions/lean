import SqrtDiffusion.Algorithm.V3ComparisonFirstException
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLMeasurableMain
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundaryWork

/-! # The T5 per-step layer as `StepBound`s of the potential intervals

`docs/implementation/V3-comparison.md`.  The per-step bounds of `prop:certificate`(ii) (coarse steps,
`dirKLMsException_measurable_and_prob_le`) and of `lem:boundary-step` (boundary steps, `cacheFailure_le`,
`startBad_measure_le`) in the form of `StepBound` of `V3ComparisonFirstException`:

* `stepBound_coarse`: for a coarse step of size `h ∈ (h_f, h_c]` starting at `s` with `s + 4h ≤ u_max`
  the first exception `dirKLMsException` has mass at most `α h + a` against every finite `μ ≤ q_s`, where
  `α = K 𝔏₂⁹ ε_sc²/η` and `a = e^{-𝔏₁} + (280 C₀⁴ + 16·264 C₀⁴ 𝔏₂ + 8) e^{-c_* 𝔏₁}`
  (`dirKLMs_card_slot_le` makes the tail uniform in `h`);
* `stepBound_boundary`: for a boundary step (`h ≤ h_f`) the exception `boundaryException` has mass at most
  `2𝔏₂² ε_sc²/𝔡₂ + e^{-𝔏₁}`.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3Comparison

open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
  SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards DirApproxSchedData

/-- The slope `α = K 𝔏₂⁹ ε_sc²/η` of the coarse per-step bound `α h + a`. -/
def coarseSlope (S : DirApproxSchedData) (εsc : ℝ) : ℝ :=
  dirKLPredScoreConst S * S.L2 ^ 9 * εsc ^ 2 / S.eta

/-- The tail `a` of the coarse per-step bound (independent of `h`). -/
def coarseTail (S : DirApproxSchedData) : ℝ :=
  Real.exp (-S.L1) +
    (280 * S.c.C0 ^ 4 + 16 * (264 * S.c.C0 ^ 4 * S.L2) + 8) * Real.exp (-(dirKLMsRate S * S.L1))

theorem coarseSlope_nonneg (S : DirApproxSchedData) (εsc : ℝ) : 0 ≤ coarseSlope S εsc := by
  have := dirKLPredScoreConst_nonneg S
  have := S.L2_pos
  have := S.sched.eta_pos
  unfold coarseSlope
  positivity

theorem coarseTail_nonneg (S : DirApproxSchedData) : 0 ≤ coarseTail S := by
  have := S.c.one_le_C0
  have := S.L2_pos
  unfold coarseTail
  positivity

section Coarse

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
  (hs : s ≤ -Real.log S.data.delta / 2)
  (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support ≤ S.data.dstar)
include G hκ hκmix hκlow hF hhi hprior hscore hass hu hs hd

/-- **The per-step bound of a coarse step as a `StepBound`** (`prop:certificate`(ii)). -/
theorem stepBound_coarse :
    StepBound (Channel.outputLaw prior) s (dirApproxV3KLSeedLaw (schedParams S h) ι)
      (dirKLMsException S h prior score s)
      (ENNReal.ofReal (coarseSlope S εsc * h + coarseTail S)) := by
  intro μ hf hμ hμ1
  have h0 := (dirKLMsException_measurable_and_prob_le G hκ hκmix hκlow hF hhi prior hprior score hscore s
    umax εsc hass hu hs hd μ hμ hμ1).2
  refine h0.trans ?_
  have hη := S.sched.eta_pos
  have hL2 := S.L2_pos
  have hh : 0 < h := lt_of_le_of_lt S.sched.hF_pos.le hF
  have hK := dirKLPredScoreConst_nonneg S
  have hC0 := S.c.one_le_C0
  have hN := dirKLMs_card_slot_le (S := S) (h := h)
  have hA : 0 ≤ dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta := by positivity
  have hB : 0 ≤ Real.exp (-S.L1) + (280 * S.c.C0 ^ 4 + 16 *
      (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
        Real.exp (-(dirKLMsRate S * S.L1)) := by positivity
  rw [← ENNReal.ofReal_add hA hB]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : coarseSlope S εsc * h = dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta := by
    unfold coarseSlope
    ring
  rw [e]
  have hex : (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
      Real.exp (-(dirKLMsRate S * S.L1)) ≤
      (280 * S.c.C0 ^ 4 + 16 * (264 * S.c.C0 ^ 4 * S.L2) + 8) * Real.exp (-(dirKLMsRate S * S.L1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  unfold coarseTail
  linarith

end Coarse

section Boundary

open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary
open SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer

variable (S : DirApproxSchedData)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- **The per-step bound of a boundary step as a `StepBound`** (`lem:boundary-step`). -/
theorem stepBound_boundary (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (hscore : Measurable (Function.uncurry score)) {umax εsc s : ℝ} (h : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc) (hs : s ≤ umax)
    (hcm : S.X.cm ≤ 1 / 32) (hCm : 512 * S.X.cm ≤ S.X.Cm) (hsδ : s ≤ -Real.log S.data.delta / 2)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤
      S.data.dstar) :
    StepBound (Sd := PUnit) (Channel.outputLaw prior) s (Measure.dirac PUnit.unit)
      (boundaryException S prior score s h ×ˢ Set.univ)
      (ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + ENNReal.ofReal (Real.exp (-S.L1))) := by
  refine StepBound.noSeeds _ _ _ _ (fun μ _ hμ _ => ?_)
  exact (measure_union_le _ _).trans (add_le_add
    (cacheFailure_le S prior score hscore h hass hs μ hμ)
    (startBad_measure_le S prior hcm hCm hsδ hdim μ hμ))

end Boundary

end SqrtDiffusion.Algorithm.V3Comparison
