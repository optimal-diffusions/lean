import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarse
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExcClean

/-!
# `lem:last-coarse-acceptance` against the manuscript's first exception `dirKLMsException`

`docs/implementation/T5-v3-lastcoarse-ms.md`.  `DirApproxV3KLLastCoarse` states the last coarse step acceptance outside `dirKLPredFirstException`, which contains the localization at the last
Euler slot and whose probability is not bounded.  Here the same statements are made against `dirKLMsException` (`DirApproxV3KLFirstExcDef`), the failure of a starting posterior moment bound, of a
randomization bound or of a prescribed score error bound (`global_accuracy.tex` l. 114), whose per-step probability is bounded by `dirKLMs_exception_le_exp`.

* `lastCoarse_acceptance_approx_ms_of_le`, `lastCoarse_acceptance_approx_ms`: every history outside `dirKLMsException` is accepted.  The exact-score comparison hypotheses of (iii) are derived
  from the starting moment event (`lastCoarse_exactComparison_small`, `lastCoarse_hexact_nodes`); the last-slot localization comes from `dirKLMs_good_of_completeness`.  No `κ ≤ 1/64`,
  no `κ_mix` hypothesis.
* `lastCoarse_no_fine_children_ms`: geometry of the last dyadic depth plus acceptance outside `dirKLMsException`.
* `lastCoarse_rejection_prob_le`, `lastCoarse_rejection_prob_le_weight`: the rejection set is contained in `dirKLMsException`, so its probability is at most
  `K 𝔏₂⁹ h ε_sc²/η + e^{-𝔏₁} + (280 C₀⁴ + 16 N + 8) e^{-c_* 𝔏₁}` (needs `κ ≤ 1/64`, `κ_mix ∈ [1/4 + 4/𝔏₁, 1]` as `dirKLMs_exception_le_exp`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

section Residual

variable {S : DirApproxSchedData} (G : DirKLSchedCal S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
variable (GLc : DirKLSchedCalLast S)
variable {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF)
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
include G GLc hlo hhi h2 hprior hscore hass hu

/-- **`lem:last-coarse-acceptance` (approximate scores, `h_f ≤ h ≤ min{h_c, 2 h_f}`) outside the manuscript's first exception.**  Every history outside `dirKLMsException` (failure of the starting
posterior moment bound, a randomization bound or a prescribed score error bound) is accepted by the coarse local step.  The comparison hypotheses of `prop:predictor-certificate` (iii) are
derived from the starting moment event (a component of the exception, `dirKLMs_start_of_not`); the localization at the last Euler slot is derived from them
(`dirKLMs_good_of_completeness`), not assumed. -/
theorem lastCoarse_acceptance_approx_ms_of_le :
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLMsException S h prior score s →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  intro q hq
  have hmS : PosteriorExpMoment prior s q.1 (1 / 32) (16 * S.d1) := dirKLMs_start_of_not hq
  obtain ⟨h1, h2', h3, h4⟩ := lastCoarse_exactComparison_small S prior GLc.cm_eq GLc.Cm_eq hlo hhi h2 q.1 s hmS
  have hgood := dirKLMs_good_of_completeness G hlo hhi prior score s q hq h1 h2' h3 h4
  have hq' := hq
  simp only [dirKLMsException, dirKLMsRandomization, dirKLMsFalseRejection, mem_union, not_or] at hq'
  exact dirKLPred_completeness_nodes G hlo hhi prior hprior score hscore s umax εsc hass hu q hgood hq'.2.1.2.1
    hq'.2.1.2.2 h1 h2' h3 h4 le_rfl (lastCoarse_hexact_nodes G prior GLc.cm_eq GLc.Cm_eq hlo hhi h2 q.1 s hmS)

omit hlo in
/-- **`lem:last-coarse-acceptance` (approximate scores) for `h_f < h ≤ min{h_c, 2 h_f}` outside `dirKLMsException`.** -/
theorem lastCoarse_acceptance_approx_ms (hF : S.hF < h) :
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) × DirApproxV3KLFlat (schedParams S h) (Fin S.data.d),
      q ∉ dirKLMsException S h prior score s →
      (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true :=
  lastCoarse_acceptance_approx_ms_of_le G prior GLc hF.le hhi h2 hprior score hscore s umax εsc hass hu

end Residual

section Rejection

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
  (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1) (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
  (hs : s ≤ -Real.log S.data.delta / 2)
  (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar)
include G GLc hκ hκmix hκlow hF hhi h2 hprior hscore hass hu hs hd

/-- **A rejection at the last coarse step size is an exception, and exceptions are rare.**  For a finite measure `μ ≤ q_s` with `μ(univ) ≤ 1` of starting points, the probability (under `μ ⊗ ν`) that
the coarse step on `[s, s + h]`, `h_f < h ≤ min{h_c, 2 h_f}`, rejects is at most
`K 𝔏₂⁹ h ε_sc²/η + e^{-𝔏₁} + (280 C₀⁴ + 16 N + 8) e^{-c_* 𝔏₁}`
(`rejection ⊆ dirKLMsException` by `lastCoarse_acceptance_approx_ms`, then `dirKLMs_exception_le_exp`). -/
theorem lastCoarse_rejection_prob_le
    (μ : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)
    (hμ1 : μ univ ≤ 1) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
      {q | ¬ (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true} ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal (Real.exp (-S.L1) +
          (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
            Real.exp (-(dirKLMsRate S * S.L1))) := by
  refine le_trans (measure_mono ?_)
    (dirKLMs_exception_le_exp G hκ hκmix hκlow hF hhi prior hprior score hscore s umax εsc hass hu hs hd μ hmu hμ1)
  intro q hq
  by_contra hqn
  exact hq (lastCoarse_acceptance_approx_ms G prior GLc hhi h2 hprior score hscore s umax εsc hass hu hF q hqn)

/-- **The same for a starting weight `w ∈ [0,1]` against `q_s`** (`μ = w q_s`): the probability that the last coarse step rejects is at most
`K 𝔏₂⁹ h ε_sc²/η + e^{-𝔏₁} + (280 C₀⁴ + 16 N + 8) e^{-c_* 𝔏₁}`. -/
theorem lastCoarse_rejection_prob_le_weight
    (w : EuclideanSpace ℝ (Fin S.data.d) → ℝ) (hw : Measurable w) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (((Channel.outputLaw prior s).withDensity fun x => ENNReal.ofReal (w x)).prod
        (dirApproxV3KLSeedLaw (schedParams S h) (Fin S.data.d)))
      {q | ¬ (dirApproxV3KLCoarsePotential (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true} ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal (Real.exp (-S.L1) +
          (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
            Real.exp (-(dirKLMsRate S * S.L1))) := by
  refine le_trans (measure_mono ?_)
    (dirKLMs_exception_le_exp_weight G hκ hκmix hκlow hF hhi prior hprior score hscore s umax εsc hass hu hs hd w hw hw01)
  intro q hq
  by_contra hqn
  exact hq (lastCoarse_acceptance_approx_ms G prior GLc hhi h2 hprior score hscore s umax εsc hass hu hF q hqn)

end Rejection

section Controller

open SqrtDiffusion.Algorithm

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (GLc : DirKLSchedCalLast S)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
  (hscore : Measurable (Function.uncurry score))
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)

include G GLc hprior hscore hass in
/-- **No adaptive fine children before the first exception** (`lem:last-coarse-acceptance`, vocabulary of the controller `ShiftedGrid.ControllerStep`), against the manuscript's first exception
`dirKLMsException`: for a coarse address `a` of the last dyadic depth whose interval has length at most `h_c`, the length lies in `(h_f, 2 h_f]`, the two children that a rejection would create are
fine, and every history outside `dirKLMsException` is accepted by the coarse step.  Geometry plus acceptance; **not** a Lean statement that the controller's `fail` transition is unreachable
(the controller is an abstract state machine; the link `fail ↔ accepted = false` is the specification of the local step). -/
theorem lastCoarse_no_fine_children_ms (g : ShiftedGrid) {m : ℕ} (hf : 0 < S.hF) (a : g.CoarseAddress S.hF m)
    (ha : a.2.1.val + 1 = g.fineDepth S.hF)
    (hC : (g.intervalView (g.coarseInclusion a)).length ≤ S.hC)
    (hu : (g.intervalView (g.coarseInclusion a)).left + 3 * (g.intervalView (g.coarseInclusion a)).length +
      Real.log (Oracle.queryScale (S.prec (g.intervalView (g.coarseInclusion a)).length)) ≤ umax) :
    S.hF < (g.intervalView (g.coarseInclusion a)).length ∧
    (g.intervalView (g.coarseInclusion a)).length ≤ 2 * S.hF ∧
    (g.intervalView (g.coarseLeft a)).length ≤ S.hF ∧ (g.intervalView (g.coarseRight a)).length ≤ S.hF ∧
    ∀ q : EuclideanSpace ℝ (Fin S.data.d) ×
        DirApproxV3KLFlat (schedParams S (g.intervalView (g.coarseInclusion a)).length) (Fin S.data.d),
      q ∉ dirKLMsException S (g.intervalView (g.coarseInclusion a)).length prior score
        (g.intervalView (g.coarseInclusion a)).left →
      (dirApproxV3KLCoarsePotential (schedParams S (g.intervalView (g.coarseInclusion a)).length)
        (schedParams_two_le_J S _) (schedParams_Nval_pos S _) (g.intervalView (g.coarseInclusion a)).left
        (g.intervalView (g.coarseInclusion a)).length q.1
        (dirApproxV3KLToSeeds q.2) score).accepted = true := by
  have hK : 0 < g.fineDepth S.hF := by omega
  have hlen : (g.intervalView (g.coarseInclusion a)).length = g.mesh (g.fineDepth S.hF - 1) := by
    show (g.descendantView _ _ _).length = _
    rw [g.descendantView_length]
    congr 1
    show a.2.1.val = _
    omega
  have hb := g.final_coarse_parent_bounds hf hK
  have hc := g.finalChildren_lengths hf a ha
  rw [hlen]
  refine ⟨hb.1, hb.2, hc.2.1, hc.2.2.2, ?_⟩
  rw [← hlen] at hb ⊢
  exact lastCoarse_acceptance_approx_ms G prior GLc (by rw [hlen] at hC ⊢; exact hC) (by linarith [hb.2]) hprior score hscore _ umax εsc hass hu hb.1

end Controller

end SqrtDiffusion.Algorithm.DirectApprox
