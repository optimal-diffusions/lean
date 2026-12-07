import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLMeasurableException
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExcClean

/-!
# The first exception `dirKLMsException` is measurable; measurability and probability bound packaged for T8

`docs/implementation/T5-v3-measurable.md`.

* `measurableSet_dirKLMsStartFail`, `measurableSet_dirKLMsScoreException`, `measurableSet_dirKLMsFalseDecision`,
  `measurableSet_dirKLMsFalseRejection`, `measurableSet_dirKLMsDensity`, `measurableSet_dirKLMsRandomization`:
  the components of the first exception of `DirApproxV3KLFirstExcDef`;
* **`measurableSet_dirKLMsException`**: `MeasurableSet (dirKLMsException S h prior score s)` as a subset of
  `(starting point, flat seeds)`, for a jointly measurable approximate score `hscore : Measurable (uncurry score)` and a prior
  with finite second moment (`hprior`, needed for the measurability of the exact-score nominal maps in the density comparison);
* **`dirKLMsException_measurable_and_prob_le`**: the event is measurable *and* `(μ ⊗ ν)(event)` is at most the explicit bound of
  `dirKLMs_exception_le_exp`, for every finite `μ ≤ q_s` with `μ(univ) ≤ 1`.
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

namespace MeasurableSlots

section Imp

variable {Ω' : Type*} [MeasurableSpace Ω']

theorem measurableSet_imp {A B : Ω' → Prop} (hA : MeasurableSet {q | A q}) (hB : MeasurableSet {q | B q}) :
    MeasurableSet {q | A q → B q} := by
  have : {q | A q → B q} = {q | A q}ᶜ ∪ {q | B q} := by
    ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [this]; exact hA.compl.union hB

end Imp

section Ret

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score))

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι
local notation "E" => EuclideanSpace ℝ ι

include hscore

/-- The Gaussian retention clause of the own draw of a non-cache evaluation is a measurable condition. -/
theorem measurableSet_retOwn (T : E → E) (hT : Measurable T) (L c : ℝ) (e : DirApproxV3KLEval P) (he : e.1 ≠ .cache) :
    MeasurableSet {q : Ω | DirKLRetOwn prior P hJ hNv s h score T L c e q} := by
  have hsh := measurable_dirKLEvalShift prior P hJ hNv s h score hscore T hT e
  have hown : Measurable (fun q : Ω => dirKLEvalOwn P e (q.2 e.1)) :=
    (dirKLEvalOwn_mp P e he).measurable.comp ((measurable_pi_apply e.1).comp measurable_snd)
  exact measurableSet_imp (measurableSet_le (hsh.norm.pow_const 2) measurable_const)
    (measurableSet_le (hown.inner hsh) measurable_const)

theorem measurableSet_retOwnAll (T : DirApproxV3KLEval P → E → E) (hT : ∀ e, Measurable (T e)) (L c : ℝ) :
    MeasurableSet (dirKLRetOwnAll prior P hJ hNv s h score T L c) := by
  have : dirKLRetOwnAll prior P hJ hNv s h score T L c =
      ⋂ e : DirApproxV3KLEval P, {q : Ω | e.1 ≠ .cache → DirKLRetOwn prior P hJ hNv s h score (T e) L c e q} := by
    ext q; simp only [dirKLRetOwnAll, mem_ofPred_eq, mem_iInter]
  rw [this]
  have : Countable (DirApproxV3KLEval P) := Finite.to_countable
  refine MeasurableSet.iInter fun e => ?_
  by_cases he : e.1 = .cache
  · simp only [he, ne_eq, not_true_eq_false, false_imp_iff, ofPred_true]
    exact MeasurableSet.univ
  · simp only [ne_eq, he, not_false_eq_true, true_imp_iff]
    exact measurableSet_retOwn prior P hJ hNv s h score hscore (T e) (hT e) L c e he

end Ret

end MeasurableSlots

section Components

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (S : DirApproxSchedData) (h : ℝ) (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score)) (s : ℝ)

include hscore

/-- The exceptional event of localization is measurable. -/
theorem measurableSet_dirKLMsStartFail : MeasurableSet (dirKLMsStartFail S h prior score s) :=
  (MeasurableSlots.measurableSet_asmLoc prior (schedParams S h) (schedParams_two_le_J S h) s h score hscore
    (kSide S dirKLPredTheta) (klSched S h) .startCov).compl

/-- The exceptional events of the prescribed score error bounds are measurable. -/
theorem measurableSet_dirKLMsScoreException : MeasurableSet (dirKLMsScoreException S h prior score s) :=
  MeasurableSlots.measurableSet_dirKLGoodScoreBucket prior (schedParams S h) (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) s h score hscore (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
    (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h)

/-- The false decisions of the tests are measurable. -/
theorem measurableSet_dirKLMsFalseDecision : MeasurableSet (dirKLMsFalseDecision S h prior score s) :=
  MeasurableSlots.measurableSet_dirKLGoodDeliv prior (schedParams S h) (schedParams_two_le_J S h)
    (schedParams_Nval_pos S h) s h score hscore (kSide S dirKLPredTheta) (knSched S h (dirKLPredTheta / 90))
    (knSched S h (dirKLPredTheta / 90)) (S.Ec h) (klSched S h)

/-- The false rejections of the tests are measurable. -/
theorem measurableSet_dirKLMsFalseRejection : MeasurableSet (dirKLMsFalseRejection S h prior score s) := by
  have : Countable (DirApproxV3KLSlot (schedParams S h)) := Finite.to_countable
  refine (MeasurableSet.iUnion fun σ => ?_).union ?_
  · exact (dirApproxV3KL_measurableSet_reach score hscore (schedParams S h) (schedParams_two_le_J S h) s h σ).inter
      (dirKL_measurableSet_rejFlag (prior := prior) (hJ := schedParams_two_le_J S h) (s := s) (h := h) (score := score)
        (k := kSide S dirKLPredTheta) (Ec := S.Ec h) hscore σ)
  · exact MeasurableSlots.measurableSet_klRejFlag prior (schedParams S h) s h score hscore (klSched S h)
      (1 / (8 * S.L2))

variable (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
include hprior

/-- The forward KL retention at the good starting points is measurable. -/
theorem measurableSet_dirKLPredRetKL : MeasurableSet (dirKLPredRetKL S h prior score s) := by
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hb : ∀ j, Measurable (dirKLPredBarX S h prior s j) := fun j => Posterior.measurable_eulerMap prior hp2 s _
  have hcm : Measurable (fun z : EuclideanSpace ℝ ι => dirApproxV3Cache score s z) :=
    dirApproxV3Measurable_cache score hscore s measurable_id
  have hGm : Measurable (fun f : DirApproxV3KLFlat (schedParams S h) ι => fun i j => (dirApproxV3KLToSeeds f).gauss i j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      dirApproxV3KL_measurable_gauss (schedParams S h) (F := fun f : DirApproxV3KLFlat (schedParams S h) ι => f)
        measurable_id i j
  have hfm : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat (schedParams S h) ι =>
      (q.1, fun i j => (dirApproxV3KLToSeeds q.2).gauss i j)) := measurable_fst.prodMk (hGm.comp measurable_snd)
  have hdmeas : ∀ k : Fin S.J × Fin (S.J + 2) × Bool, Measurable (Tests.klSignedDir (ι := ι) S.J S.J k) :=
    fun k => (Tests.measurePreserving_klSignedDir S.J S.J k).measurable
  have hR : MeasurableSet (Tests.klRetentionAll prior s (Real.exp (3 * h)) (S.prec h) S.J S.J (fun z => z)
      (fun z => dirApproxV3Cache score s z) (dirKLPredBarX S h prior s)) :=
    Tests.measurableSet_klCommonRetention prior s
      (fun k : Fin S.J × Fin (S.J + 2) × Bool => Tests.approxKLScale (Real.exp (3 * h)) S.J k.2.1)
      (fun k => Tests.approxKLPrecision (Real.exp (3 * h)) (S.prec h) S.J k.2.1) (fun z => z)
      (fun z => dirApproxV3Cache score s z) (fun k => dirKLPredBarX S h prior s k.2.1) (Tests.klSignedDir S.J S.J)
      measurable_id hcm (fun k => hb k.2.1) hdmeas
  refine MeasurableSlots.measurableSet_imp ?_ (hR.preimage hfm)
  exact measurable_fst (measurableSet_dirKLPredStart S h prior score s hscore)

/-- The retention event of the density comparison is measurable, so its complement (the exceptional event of randomization of the density
comparison) is measurable. -/
theorem measurableSet_dirKLPredRetAll : MeasurableSet (dirKLPredRetAll S h prior score s) := by
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  exact (measurableSet_dirKLPredRetKL S h prior score hscore s hprior).inter
    (MeasurableSlots.measurableSet_retOwnAll prior (schedParams S h) (schedParams_two_le_J S h)
      (schedParams_Nval_pos S h) s h score hscore _
      (measurable_dirKLExactMap prior (schedParams S h) (schedParams_two_le_J S h) (schedParams_Nval_pos S h) s h
        hp2 S.A.cRho le_rfl) S.L1 1)

theorem measurableSet_dirKLMsDensity : MeasurableSet (dirKLMsDensity S h prior score s) :=
  (measurableSet_dirKLPredRetAll S h prior score hscore s hprior).compl

theorem measurableSet_dirKLMsRandomization : MeasurableSet (dirKLMsRandomization S h prior score s) :=
  ((measurableSet_dirKLMsFalseDecision S h prior score hscore s).union
    (measurableSet_dirKLMsFalseRejection S h prior score hscore s)).union
    (measurableSet_dirKLMsDensity S h prior score hscore s hprior)

/-- **The first exception `dirKLMsException` of the approximate-score coarse step is a measurable set of
`(starting point, flat seeds)`** (a per-step event: this is the per-step ingredient of `prop:first-exception`'s measurability; the run-level first exception on the recorded history is T8 and is not claimed).
Hypotheses: the approximate score is jointly measurable and the prior has a finite second moment (as in the capstone). -/
theorem measurableSet_dirKLMsException : MeasurableSet (dirKLMsException S h prior score s) :=
  ((measurableSet_dirKLMsStartFail S h prior score hscore s).union
    (measurableSet_dirKLMsScoreException S h prior score hscore s)).union
    (measurableSet_dirKLMsRandomization S h prior score hscore s hprior)

end Components


section Packaged

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
  (hs : s ≤ -Real.log S.data.delta / 2)
  (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support ≤ S.data.dstar)
include G hκ hκmix hκlow hF hhi hprior hscore hass hu hs hd

/-- **Packaging for T8: the first exception of the coarse step is measurable and its probability is at most the explicit per-step bound.**
For every finite measure `μ ≤ q_s` of starting points with `μ(univ) ≤ 1`, the set `dirKLMsException S h prior score s ⊆ (starting point, flat seeds)`
is measurable and

`(μ ⊗ ν)(dirKLMsException) ≤ K 𝔏₂⁹ h ε_sc²/η + e^{-𝔏₁} + (280 C₀⁴ + 16 N + 8) e^{-c_* 𝔏₁}`

(`dirKLMs_exception_le_exp`; `ν = dirApproxV3KLSeedLaw`). -/
theorem dirKLMsException_measurable_and_prob_le
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)
    (hμ1 : μ univ ≤ 1) :
    MeasurableSet (dirKLMsException S h prior score s) ∧
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLMsException S h prior score s) ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal (Real.exp (-S.L1) +
          (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
            Real.exp (-(dirKLMsRate S * S.L1))) :=
  ⟨measurableSet_dirKLMsException S h prior score hscore s hprior,
    dirKLMs_exception_le_exp G hκ hκmix hκlow hF hhi prior hprior score hscore s umax εsc hass hu hs hd μ hmu hμ1⟩

end Packaged


end SqrtDiffusion.Algorithm.DirectApprox
