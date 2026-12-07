import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLitProb
import SqrtDiffusion.Algorithm.V3ComparisonStepBounds

/-!
# The literal predictor exception: measurability and the per-step bound (slice E, part 2)

`docs/upper/full-coverage-20261020/LITERAL-EVENT-SIGNATURES.md`, Slice E.  Manuscript: `top_down_proof.tex`, lines 1060-1100 (`prop:certificate`(ii)).

* `measurableSet_dirKLLitRawFail`, `measurableSet_dirKLLitReplicaFail`, `measurableSet_dirKLLitException`: the literal exception is a measurable set of
  `(starting point, flat seeds)` (the raw failure through its address form, the replica failure through `measurableSet_prefixKLArrayFailure_run`);
* `dirKLLit_measurable_and_prob_le`: measurability together with the bound `e^{-𝔏₁} + dirKLLitScoreBound + dirKLMsRandBound` of `dirKLLit_exception_le`, for every finite `μ ≤ q_s`;
* `dirKLLit_exception_le_exp`: the explicit form for `μ(univ) ≤ 1` (as `dirKLMs_exception_le_exp`);
* `stepBound_coarse_lit`: the same `StepBound` as `stepBound_coarse`, for the literal exception.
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
universe u

section Measurability

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)

include hscore

/-- The raw failure of the executed trace is measurable (through its union over the reached addresses). -/
theorem measurableSet_dirKLLitRawFail : MeasurableSet (dirKLLitRawFail S h prior score s) := by
  rw [dirKLLitRawFail_eq_iUnion (S.prec_pos h)]
  have : Countable (DirApproxV3KLEval (schedParams S h)) := Finite.to_countable
  refine MeasurableSet.iUnion fun e => ?_
  refine (dirApproxV3KL_measurableSet_reach score hscore (schedParams S h) (schedParams_two_le_J S h) s h e.1).inter ?_
  exact measurableSet_lt measurable_const
    (((Tests.measurable_meanHistoryScoreError prior (Oracle.normalizedField score)
      (Oracle.measurable_normalizedField hscore) _).comp
      (measurable_dirKLAsmEvalQuery (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h score hscore e)).norm)

/-- The individual replica failure of the run is measurable (`h ≥ 0`). -/
theorem measurableSet_dirKLLitReplicaFail (hh : 0 ≤ h) (c_rep : ℝ) :
    MeasurableSet (dirKLLitReplicaFail S h prior score s c_rep) :=
  measurableSet_prefixKLArrayFailure_run prior (schedParams S h) s h (c_rep / S.L2) hh (S.prec_pos h) score hscore
    (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι => q.1) measurable_fst
    (fun q => dirApproxV3KLToSeeds q.2)
    (fun i j => dirApproxV3KL_measurable_gauss (schedParams S h) (F := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι => q.2)
      measurable_snd i j)

variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
include hprior

/-- **The literal exception of the coarse step is a measurable set of `(starting point, flat seeds)`** (`h ≥ 0`). -/
theorem measurableSet_dirKLLitException (hh : 0 ≤ h) (c_rep : ℝ) :
    MeasurableSet (dirKLLitException S h prior score s c_rep) :=
  (((measurableSet_dirKLMsStartFail S h prior score hscore s).union
    (measurableSet_dirKLMsRandomization S h prior score hscore s hprior)).union
    (measurableSet_dirKLLitRawFail S h prior score hscore s)).union
    (measurableSet_dirKLLitReplicaFail S h prior score hscore s hh c_rep)

end Measurability

section Packaged

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
  {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
  (hs : s ≤ -Real.log S.data.delta / 2)
  (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support ≤ S.data.dstar)
include G hκ hκmix hκlow hlo hhi hprior hscore hass hu hs hd

/-- **Measurability and the probability bound of the literal first exception** (`prop:certificate`(ii), `c_rep = dirKLRepConst`).  For every finite `μ ≤ q_s` (no
normalization and no independence assumed; the restriction to the good starting points is applied before the Gaussian arrays are drawn), the literal exception is
a measurable set of `(starting point, flat seeds)` and

`(μ ⊗ ν)(dirKLLitException) ≤ e^{-𝔏₁} + dirKLLitScoreBound S h ε_sc + dirKLMsRandBound S h μ`. -/
theorem dirKLLit_measurable_and_prob_le
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s) :
    MeasurableSet (dirKLLitException S h prior score s dirKLRepConst) ∧
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLLitException S h prior score s dirKLRepConst) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) + dirKLLitScoreBound S h εsc + dirKLMsRandBound S h μ :=
  ⟨measurableSet_dirKLLitException S h prior score hscore s hprior (S.sched.hF_pos.trans_le hlo).le dirKLRepConst,
    dirKLLit_exception_le G hlo hhi hκ hκmix hκlow prior hprior score hscore s μ hmu umax εsc hass hu hs hd⟩

/-- **The explicit form of the literal bound** for `μ(univ) ≤ 1`:
`(μ ⊗ ν)(dirKLLitException) ≤ K 𝔏₂⁹ h ε_sc²/η + e^{-𝔏₁} + (280 C₀⁴ + 16 N + 8) e^{-c_* 𝔏₁}` (the right-hand side of `dirKLMs_exception_le_exp`). -/
theorem dirKLLit_exception_le_exp
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)
    (hμ1 : μ univ ≤ 1) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLLitException S h prior score s dirKLRepConst) ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal (Real.exp (-S.L1) +
          (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
            Real.exp (-(dirKLMsRate S * S.L1))) := by
  refine (dirKLLit_exception_le G hlo hhi hκ hκmix hκlow prior hprior score hscore s μ hmu umax εsc hass hu hs hd).trans ?_
  have h1 := dirKLLitScoreBound_le_clean G hlo hhi εsc
  have h2 := dirKLMsRandBound_le_exp hlo μ
  have hC : 0 ≤ (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
      Real.exp (-(dirKLMsRate S * S.L1)) := by
    have := S.c.one_le_C0
    have := dirKLMs_exp_pos S
    positivity
  have h3 : μ univ * ENNReal.ofReal ((280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
      Real.exp (-(dirKLMsRate S * S.L1))) ≤
      ENNReal.ofReal ((280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
        Real.exp (-(dirKLMsRate S * S.L1))) := by
    calc _ ≤ 1 * ENNReal.ofReal _ := by gcongr
      _ = _ := one_mul _
  calc _ ≤ ENNReal.ofReal (Real.exp (-S.L1)) + ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal ((280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
          Real.exp (-(dirKLMsRate S * S.L1))) :=
        add_le_add (add_le_add le_rfl h1) (h2.trans h3)
    _ = _ := by
        rw [ENNReal.ofReal_add (Real.exp_pos _).le hC]
        ring

end Packaged

section StepBoundLit

open SqrtDiffusion.Algorithm.V3Comparison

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

/-- **The per-step bound of a coarse step as a `StepBound` for the literal exception** (`prop:certificate`(ii)): the same right-hand side `α h + a` as
`stepBound_coarse`, against every finite `μ ≤ q_s` with `μ(univ) ≤ 1`. -/
theorem stepBound_coarse_lit :
    StepBound (Channel.outputLaw prior) s (dirApproxV3KLSeedLaw (schedParams S h) ι)
      (dirKLLitException S h prior score s dirKLRepConst)
      (ENNReal.ofReal (coarseSlope S εsc * h + coarseTail S)) := by
  intro μ hf hμ hμ1
  have h0 := dirKLLit_exception_le_exp G hκ hκmix hκlow hF.le hhi prior hprior score hscore s umax εsc hass hu hs hd μ hμ hμ1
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

end StepBoundLit

end SqrtDiffusion.Algorithm.DirectApprox
