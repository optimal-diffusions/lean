import DiffusionLower.Companion.ProgramAdaptiveMeasurability
import DiffusionLower.Companion.AuxiliaryProgram
import DiffusionLower.Companion.ProgramMixture
import DiffusionLower.Companion.AdaptiveCountLaw
import SqrtDiffusion.Algorithm.V3HeadlineKL

/-!
# The actual public KL sampler in the original oracle model

Both concrete branches and their public seed laws are fixed before the input.
Branch selection makes no score evaluation. Output-law and actual-count joins
are separate: the adaptive source run stores reserved allowances. No desired
law, measurable-family or count premise is retained in the final endpoints.
-/

noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace DiffusionLower.Companion.KLProgram
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Algorithm.V3KL SqrtDiffusion.Algorithm.V3Headline

variable (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data)
  (esc epsbar : ℝ) (hesc : 0 ≤ esc) (hle : esc ≤ epsbar)
  (hsmall : klCH T * (data.xi ^ 2 +
    (T.CB * Real.sqrt (data.dstar / sched.n0) * V3Headline.L0 data ^ T.bexp) ^ 2 * epsbar ^ 2) ≤ 1 / 4)

abbrev scales := klScalesB T data sched epsbar esc hesc hle hsmall
local notation "sc" => scales T data sched esc epsbar hesc hle hsmall
local notation "cap" => klCap T data sched esc epsbar hesc hle hsmall
local notation "theta" => klTheta T data sched esc epsbar hesc hle hsmall

def radius : ℝ := Real.sqrt (auxRadiusSq 16384 (sc).dstar (sc).Lu (sc).epsH)

abbrev AdaptiveSeed := SeededAdaptiveProgram.Seed T.toEarlyChoiceV3A data sched
abbrev AuxiliarySeed := AuxiliaryProgram.Seed data.d 512
  (radius T data sched esc epsbar hesc hle hsmall) (sc).Lu (sc).epsH (max 1 ⌈(sc).Lu⌉₊)
abbrev Seed := AdaptiveSeed T data sched ⊕ AuxiliarySeed T data sched esc epsbar hesc hle hsmall

abbrev adaptive : AdaptiveSeed T data sched → ScoreProgramBridge.Program data.d :=
  SeededAdaptiveProgram.adaptiveProgram T.toEarlyChoiceV3A data sched cap
abbrev auxiliary : AuxiliarySeed T data sched esc epsbar hesc hle hsmall → ScoreProgramBridge.Program data.d :=
  AuxiliaryProgram.auxiliaryProgram 512 (radius T data sched esc epsbar hesc hle hsmall)
    sched.common.uMin (sc).Lu (sc).epsH data.delta

/-- The actual branch family; the seed tag is a pure branch choice. -/
def program : Seed T data sched esc epsbar hesc hle hsmall → ScoreProgramBridge.Program data.d :=
  ProgramMixture.mixtureProgram (adaptive T data sched esc epsbar hesc hle hsmall)
    (auxiliary T data sched esc epsbar hesc hle hsmall)

def auxiliarySeedLaw : Measure (AuxiliarySeed T data sched esc epsbar hesc hle hsmall) :=
  AuxiliaryProgram.seedLaw data.d 512 (radius T data sched esc epsbar hesc hle hsmall)
    (sc).Lu (sc).epsH (max 1 ⌈(sc).Lu⌉₊)

instance : IsProbabilityMeasure (auxiliarySeedLaw T data sched esc epsbar hesc hle hsmall) := by
  unfold auxiliarySeedLaw
  infer_instance

/-- Natural sum law with the exact source mixture weights. -/
def seedLaw : Measure (Seed T data sched esc epsbar hesc hle hsmall) :=
  ProgramMixture.mixtureSeedLaw (SeededAdaptiveProgram.seedLaw T.toEarlyChoiceV3A data sched)
    (auxiliarySeedLaw T data sched esc epsbar hesc hle hsmall) theta

 theorem seedLaw_probability : IsProbabilityMeasure (seedLaw T data sched esc epsbar hesc hle hsmall) :=
  ProgramMixture.mixtureSeedLaw_probability _ _ theta (sc).theta_pos.le (sc).theta_lt_one.le

 theorem adaptive_family : ProgramMeasurability.FamilyMeasurable
    (adaptive T data sched esc epsbar hesc hle hsmall) 0 :=
  ProgramMeasurability.adaptive T.toEarlyChoiceV3A data sched cap

 theorem auxiliary_family : ProgramMeasurability.FamilyMeasurable
    (auxiliary T data sched esc epsbar hesc hle hsmall) 0 :=
  AuxiliaryProgram.auxiliaryProgram_family 512 (radius T data sched esc epsbar hesc hle hsmall)
    sched.common.uMin (sc).Lu (sc).epsH data.delta

 theorem family : ProgramMeasurability.FamilyMeasurable (program T data sched esc epsbar hesc hle hsmall) 0 :=
  ProgramMixture.family _ _ (adaptive_family T data sched esc epsbar hesc hle hsmall)
    (auxiliary_family T data sched esc epsbar hesc hle hsmall)

/-- Exactly the original lower-model Algorithm compiler on the actual family. -/
def algorithm : Algorithm (Seed T data sched esc epsbar hesc hle hsmall)
    (Query data.d) (Euc data.d) (Euc data.d) :=
  ScoreProgramBridge.algorithm (program T data sched esc epsbar hesc hle hsmall)
    (ProgramMeasurability.compiler_adapter _ (family T data sched esc epsbar hesc hle hsmall))

 theorem algorithm_eq_mixture : algorithm T data sched esc epsbar hesc hle hsmall =
    ProgramMixture.algorithm (adaptive T data sched esc epsbar hesc hle hsmall)
      (auxiliary T data sched esc epsbar hesc hle hsmall)
      (adaptive_family T data sched esc epsbar hesc hle hsmall)
      (auxiliary_family T data sched esc epsbar hesc hle hsmall) := rfl

 theorem halts (score : Field data.d) (seed : Seed T data sched esc epsbar hesc hle hsmall) :
    (algorithm T data sched esc epsbar hesc hle hsmall).Halts (Field.onQueries score) seed :=
  ScoreProgramBridge.halts _ _ score seed

 theorem scales_Lu_pos : 0 < (sc).Lu := sub_pos.mpr sched.common.uMin_lt_uMax

variable (score : Field data.d) (hscore : Measurable (Function.uncurry score))

include hscore in
 theorem auxiliary_pair_law :
    (auxiliarySeedLaw T data sched esc epsbar hesc hle hsmall).map
      (fun seed => let result := run score (auxiliary T data sched esc epsbar hesc hle hsmall seed)
        (result.1, result.2.length)) =
      klAuxOf T data sched score hscore esc epsbar hesc hle hsmall := by
  exact AuxiliaryProgram.auxiliaryProgram_law 512 (radius T data sched esc epsbar hesc hle hsmall)
    sched.common.uMin (sc).Lu (sc).epsH score hscore (scales_Lu_pos T data sched esc epsbar hesc hle hsmall) data.delta

include hscore in
 theorem measurable_auxiliary_pair :
    Measurable (fun seed : AuxiliarySeed T data sched esc epsbar hesc hle hsmall =>
      let result := run score (auxiliary T data sched esc epsbar hesc hle hsmall seed)
      (result.1, result.2.length)) := by
  have hm := AuxiliaryProgram.measurable_pairRun 512 (radius T data sched esc epsbar hesc hle hsmall)
    sched.common.uMin (sc).Lu (sc).epsH score hscore (scales_Lu_pos T data sched esc epsbar hesc hle hsmall) (max 1 ⌈(sc).Lu⌉₊)
  have hf : Measurable (fun pair : Euc data.d × ℕ => (Real.sqrt data.delta • pair.1, pair.2)) := by fun_prop
  convert hf.comp hm using 1
  funext seed
  simp only [auxiliary, AuxiliaryProgram.auxiliaryProgram, run_map, Function.comp_def, AuxiliaryProgram.pairRun]

include hscore in
 theorem auxiliary_output_law :
    (auxiliarySeedLaw T data sched esc epsbar hesc hle hsmall).map
      (fun seed => (run score (auxiliary T data sched esc epsbar hesc hle hsmall seed)).1) =
      V3KL.output (klAuxOf T data sched score hscore esc epsbar hesc hle hsmall) := by
  have hh := congrArg (fun μ : Measure (Euc data.d × ℕ) =>
      μ.map (Prod.fst : Euc data.d × ℕ → Euc data.d))
    (auxiliary_pair_law T data sched esc epsbar hesc hle hsmall score hscore)
  rw [Measure.map_map measurable_fst
    (measurable_auxiliary_pair T data sched esc epsbar hesc hle hsmall score hscore)] at hh
  exact hh

include hscore in
 theorem auxiliary_count_integral :
    (∫⁻ seed, ((run score (auxiliary T data sched esc epsbar hesc hle hsmall seed)).2.length : ℝ≥0∞)
      ∂auxiliarySeedLaw T data sched esc epsbar hesc hle hsmall) =
      V3KL.expectedCount (klAuxOf T data sched score hscore esc epsbar hesc hle hsmall) := by
  have hh := congrArg (fun μ : Measure (Euc data.d × ℕ) => ∫⁻ pair, (pair.2 : ℝ≥0∞) ∂μ)
    (auxiliary_pair_law T data sched esc epsbar hesc hle hsmall score hscore)
  rw [lintegral_map (by fun_prop : Measurable (fun pair : Euc data.d × ℕ => (pair.2 : ℝ≥0∞)))
    (measurable_auxiliary_pair T data sched esc epsbar hesc hle hsmall score hscore)] at hh
  exact hh

variable (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
  (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))

include hmem hm hscore in
 theorem jointLaw_history :
    (SeededHistoryLaw.jointLaw T.toEarlyChoiceV3A data sched prior score cap).map Prod.fst =
      klAdaptiveLaw T data sched prior hmem hm score hscore esc epsbar hesc hle hsmall := by
  have hh := samplerHyp_of T data sched prior hmem hm score hscore
  exact SeededHistoryLaw.jointLaw_history T.toEarlyChoiceV3A data sched prior score cap hh.hprior hscore
    (capTF T.toEarlyChoiceV3A data sched prior hmem hm)

include hmem hm hscore in
 theorem adaptive_output_law :
    (SeededAdaptiveProgram.seedLaw T.toEarlyChoiceV3A data sched).map
      (fun seed => (run score (adaptive T data sched esc epsbar hesc hle hsmall seed)).1) =
      (capImpl T.toEarlyChoiceV3A data sched prior hmem hm score cap).map (outFun (nMax (T.S data sched))) := by
  have hh := samplerHyp_of T data sched prior hmem hm score hscore
  exact SeededHistoryLaw.adaptive_output_law T.toEarlyChoiceV3A data sched prior score cap hh.hprior hscore
    (capTF T.toEarlyChoiceV3A data sched prior hmem hm)

include hmem hm hscore in
 theorem output_law :
    (seedLaw T data sched esc epsbar hesc hle hsmall).map
      ((algorithm T data sched esc epsbar hesc hle hsmall).result (Field.onQueries score)) =
      V3KL.output (klRunOf T data sched prior hmem hm score hscore esc epsbar hesc hle hsmall) := by
  let _ : SamplerHyp (T.S data sched) prior score := samplerHyp_of T data sched prior hmem hm score hscore
  let _ : ScoreMeasurable (T.S data sched) score := ⟨hscore⟩
  have hmix := ProgramMixture.output_law
    (adaptive T data sched esc epsbar hesc hle hsmall) (auxiliary T data sched esc epsbar hesc hle hsmall)
    (adaptive_family T data sched esc epsbar hesc hle hsmall)
    (auxiliary_family T data sched esc epsbar hesc hle hsmall) score hscore
    (SeededAdaptiveProgram.seedLaw T.toEarlyChoiceV3A data sched)
    (auxiliarySeedLaw T data sched esc epsbar hesc hle hsmall) theta
  rw [← algorithm_eq_mixture] at hmix
  refine hmix.trans ?_
  rw [adaptive_output_law T data sched esc epsbar hesc hle hsmall score hscore prior hmem hm,
    auxiliary_output_law T data sched esc epsbar hesc hle hsmall score hscore]
  change probabilityMixture
    ((capImpl T.toEarlyChoiceV3A data sched prior hmem hm score cap).map (outFun (nMax (T.S data sched))))
    (V3KL.output (klAuxOf T data sched score hscore esc epsbar hesc hle hsmall)) theta =
    V3KL.output (probabilityMixture
      (capRunLaw T.toEarlyChoiceV3A data sched prior hmem hm score cap)
      (klAuxOf T data sched score hscore esc epsbar hesc hle hsmall) theta)
  rw [output_probabilityMixture]
  exact congrArg (fun μ : Measure (Pt (T.S data sched)) => probabilityMixture μ
    (V3KL.output (klAuxOf T data sched score hscore esc epsbar hesc hle hsmall)) theta)
    (output_capRunLaw T.toEarlyChoiceV3A data sched prior hmem hm score cap).symm

include hmem hm hscore in
 theorem expected_count :
    (∫⁻ seed, (algorithm T data sched esc epsbar hesc hle hsmall).queryCount (Field.onQueries score) seed
      ∂seedLaw T data sched esc epsbar hesc hle hsmall) =
      ENNReal.ofReal (1 - theta) *
        (∫⁻ p, (execCalls score cap (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore)
          (rr p.1) p.2 (nMax (T.S data sched)) : ℝ≥0∞)
          ∂SeededHistoryLaw.jointLaw T.toEarlyChoiceV3A data sched prior score cap) +
      ENNReal.ofReal theta * expectedCount (klAuxOf T data sched score hscore esc epsbar hesc hle hsmall) := by
  have hmix := ProgramMixture.expected_count
    (adaptive T data sched esc epsbar hesc hle hsmall) (auxiliary T data sched esc epsbar hesc hle hsmall)
    (adaptive_family T data sched esc epsbar hesc hle hsmall)
    (auxiliary_family T data sched esc epsbar hesc hle hsmall) score hscore
    (SeededAdaptiveProgram.seedLaw T.toEarlyChoiceV3A data sched)
    (auxiliarySeedLaw T data sched esc epsbar hesc hle hsmall) theta
  rw [← algorithm_eq_mixture] at hmix
  refine hmix.trans ?_
  have hh := samplerHyp_of T data sched prior hmem hm score hscore
  have ha : (∫⁻ seed, ((run score (adaptive T data sched esc epsbar hesc hle hsmall seed)).2.length : ℝ≥0∞)
      ∂SeededAdaptiveProgram.seedLaw T.toEarlyChoiceV3A data sched) =
      ∫⁻ p, (execCalls score cap (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore)
        (rr p.1) p.2 (nMax (T.S data sched)) : ℝ≥0∞)
        ∂SeededHistoryLaw.jointLaw T.toEarlyChoiceV3A data sched prior score cap :=
    AdaptiveCountLaw.trace_integral_eq_joint T.toEarlyChoiceV3A data sched prior hh.hprior score hscore cap
  exact congrArg₂ (fun a b : ℝ≥0∞ => ENNReal.ofReal (1 - theta) * a + ENNReal.ofReal theta * b)
    ha (auxiliary_count_integral T data sched esc epsbar hesc hle hsmall score hscore)

end DiffusionLower.Companion.KLProgram
