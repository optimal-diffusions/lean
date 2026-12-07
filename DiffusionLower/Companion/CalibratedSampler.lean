import DiffusionLower.Companion.CalibratedParameters
import DiffusionLower.Companion.KLProgram
import DiffusionLower.Companion.ProgramULift

/-! # A genuine calibrated sampler in the original oracle model

The table and constants are fixed before the public parameters. The actual
program and seed probability law are fixed before the unknown Input. All
raw-prefix, original-law and actual-count suppliers are discharged.
Exact contract: independent sec6_source PASS; coordinator root release.
-/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Classical
universe u
namespace DiffusionLower.Companion.CalibratedSampler
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm
open SqrtDiffusion.Algorithm.V3Headline SqrtDiffusion.Algorithm.V3KL
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3ClaimAWire
open CalibratedParameters

/-- The sampler and its private probability law are chosen before the unknown
prior and approximate score. Every seed terminates for every physical field. -/
theorem uniform_witness (d : ℕ) (D delta eps esc n : ℝ)
    (hD : 2 ≤ D) (hDd : D ≤ d) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (heps : 0 < eps) (heps1 : eps ≤ 1 / 16) (hesc : 0 ≤ esc)
    (hn : Real.sqrt D ≤ n) (hnD : n ≤ D)
    (hscore : esc ≤ cup * eps * Real.sqrt (n / D) /
      (TradeoffLower.accuracyLog d delta eps) ^ exponent) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω),
      letI := mΩ
      ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
        ∃ alg : Algorithm Ω (Query d) (Euc d) (Euc d),
          (∀ score : Field d, ∀ seed : Ω, alg.Halts (Field.onQueries score) seed) ∧
          uniformForwardKL alg μ D delta esc ≤ ENNReal.ofReal (eps ^ 2) ∧
          uniformCount alg μ D delta esc ≤ ENNReal.ofReal
            (upperConstant * n * (TradeoffLower.accuracyLog d delta eps) ^ (countExp : ℝ)) := by
  let data := calibratedData d D delta eps hD hDd hdelta hdelta1 heps heps1
  let sched := calibratedSchedule d D delta eps hD hDd hdelta hdelta1 heps heps1 n hn hnD
  have hb := calibrated_bounds d D delta eps esc n hD hDd hdelta hdelta1 heps heps1 hesc hn hnD hscore
  change 0 < V3Headline.L0 data ∧ V3Headline.L0 data ≤ TradeoffLower.accuracyLog d delta data.xi ∧
    riskConstant * V3Headline.L0 data * (data.xi ^ 2 + data.dstar / sched.n0 *
      V3Headline.L0 data ^ (2 * table.bexp) * esc ^ 2) ≤ eps ^ 2 ∧
    klCH table * (data.xi ^ 2 + (table.CB * Real.sqrt (data.dstar / sched.n0) *
      V3Headline.L0 data ^ table.bexp) ^ 2 * esc ^ 2) ≤ 1 / 4 ∧
    riskConstant * sched.n0 * V3Headline.L0 data ^ countExp ≤
      upperConstant * n * (TradeoffLower.accuracyLog d delta eps) ^ (countExp : ℝ) at hb
  let hsmall := hb.2.2.2.1
  let p := KLProgram.program table data sched esc esc hesc le_rfl hsmall
  let hp := KLProgram.family table data sched esc esc hesc le_rfl hsmall
  let μ := KLProgram.seedLaw table data sched esc esc hesc le_rfl hsmall
  let alg := KLProgram.algorithm table data sched esc esc hesc le_rfl hsmall
  let : IsProbabilityMeasure μ := KLProgram.seedLaw_probability table data sched esc esc hesc le_rfl hsmall
  have hbounds :
      uniformForwardKL alg μ data.dstar data.delta esc ≤ ENNReal.ofReal (eps ^ 2) ∧
      uniformCount alg μ data.dstar data.delta esc ≤ ENNReal.ofReal
        (upperConstant * n * (TradeoffLower.accuracyLog d delta eps) ^ (countExp : ℝ)) := by
    have each (I : Input data.d data.dstar data.delta esc) :
        klDiv I.target (outputLaw alg μ I) ≤ ENNReal.ofReal (eps ^ 2) ∧
        alg.expectedCount I.oracle μ ≤ ENNReal.ofReal
          (upperConstant * n * (TradeoffLower.accuracyLog d delta eps) ^ (countExp : ℝ)) := by
      let : @IsProbabilityMeasure (Pt (table.S data sched)) inferInstance I.prior :=
        I.isProbabilityMeasure_prior
      have hhead := headlineSpec.2.2.2.2.2.2 data sched I.prior (input_memLp I) (input_moment_bound I)
        I.field (input_score_measurable I) esc hesc (input_scoreErrorAssumption I data.delta_pos)
        (input_intrinsic I) esc le_rfl hsmall
      obtain ⟨_hprob, hrisk, _hreserved, _hcap, _hae, _haux, hinst⟩ := hhead
      have hlaw := KLProgram.output_law table data sched esc esc hesc le_rfl hsmall
        I.field (input_score_measurable I) I.prior (input_memLp I) (input_moment_bound I)
      have ht : I.target = piDelta table data sched I.prior := input_target I
      have hrisk' : klDiv I.target (outputLaw alg μ I) ≤ ENNReal.ofReal
          (riskConstant * V3Headline.L0 data * (data.xi ^ 2 + data.dstar / sched.n0 *
            V3Headline.L0 data ^ (2 * table.bexp) * esc ^ 2)) := by
        change klDiv I.target (μ.map (alg.result (Field.onQueries I.field))) ≤ _
        rw [show μ.map (alg.result (Field.onQueries I.field)) = _ from hlaw, ht]
        rw [bExp_eq] at hrisk
        exact hrisk
      have hc := hinst (SeededHistoryLaw.jointLaw table.toEarlyChoiceV3A data sched I.prior I.field
        (klCap table data sched esc esc hesc le_rfl hsmall))
        (KLProgram.jointLaw_history table data sched esc esc hesc le_rfl hsmall
          I.field (input_score_measurable I) I.prior (input_memLp I) (input_moment_bound I))
      have hcount : alg.expectedCount I.oracle μ ≤
          ENNReal.ofReal (riskConstant * sched.n0 * V3Headline.L0 data ^ countExp) := by
        change (∫⁻ seed, alg.queryCount (Field.onQueries I.field) seed ∂μ) ≤ _
        rw [show (∫⁻ seed, alg.queryCount (Field.onQueries I.field) seed ∂μ) = _ from
          KLProgram.expected_count table data sched esc esc hesc le_rfl hsmall
            I.field (input_score_measurable I) I.prior (input_memLp I) (input_moment_bound I)]
        exact hc
      exact ⟨hrisk'.trans (ENNReal.ofReal_le_ofReal hb.2.2.1),
        hcount.trans (ENNReal.ofReal_le_ofReal hb.2.2.2.2)⟩
    constructor
    · exact iSup_le fun I => (each I).1
    · exact iSup_le fun I => (each I).2
  refine ⟨ULift.{u} (KLProgram.Seed table data sched esc esc hesc le_rfl hsmall), inferInstance, ?_⟩
  refine ⟨ProgramULift.liftLaw μ, ProgramULift.liftLaw_probability μ,
    ProgramULift.liftedAlgorithm p hp, ?_, ?_, ?_⟩
  · intro score seed
    exact ProgramULift.halts p hp score seed
  · exact (ProgramULift.uniformForwardKL_eq p hp μ data.dstar data.delta esc).le.trans hbounds.1
  · exact (ProgramULift.uniformCount_eq p hp μ data.dstar data.delta esc).le.trans hbounds.2

end DiffusionLower.Companion.CalibratedSampler
