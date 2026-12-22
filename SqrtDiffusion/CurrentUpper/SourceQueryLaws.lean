import SqrtDiffusion.CurrentUpper.SourceQueryProblem

/-! Measurability, unrestricted reference law and calibrated scalar facts
for the literal source query problem. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceQueryProblem
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)
local notation "E" => EuclideanSpace ℝ (Fin d)

instance law_probability : IsProbabilityMeasure P.law := by unfold law; infer_instance
instance prefixLaw_probability (i : Fin P.nodeCount) : IsProbabilityMeasure (P.prefixLaw i) := by
  unfold prefixLaw
  infer_instance

theorem setup : P.parameters.GridSetup d :=
  P.parameters.gridSetup P.hd P.hds P.heta P.heta_one P.hdelta P.hdelta_one P.hepsilon P.hepsilon_one
    S.source.source.tuning.sigmaScale_pos S.source.source.tuning.sigmaScale_le_half
    (by change 2≤S.source.Cstar; linarith only [S.source.confidence.large])

theorem sigma_mul_ell : P.config.sigma*P.ell=S.source.source.tuning.sigmaScale := by
  have he : 0<P.ell := zero_lt_one.trans_le P.setup.confidence
  change (S.source.source.tuning.sigmaScale/P.ell)*P.ell=S.source.source.tuning.sigmaScale
  field_simp [he.ne']

theorem ell_two : 2≤P.ell := by
  have hb := (P.parameters.literal_log_geometry P.hd P.heta P.heta_one P.hdelta P.hdelta_one P.hepsilon P.hepsilon_one).1
  have hC : 64≤P.parameters.Cstar := S.source.confidence.large
  have hprod := mul_le_mul hC hb (by norm_num : (0:ℝ)≤1/2) (by linarith only [hC] : 0≤P.parameters.Cstar)
  change 2≤P.parameters.Cstar*P.parameters.baseLog d
  exact (by norm_num : (2:ℝ)≤64*(1/2)).trans hprod

theorem scalar_margins :
    0<P.tilt ∧ 1≤P.level ∧ P.level≤8*P.config.D ∧
      P.tilt≤posteriorShiftPrecisionConstant regularTubeExponent P.Cmoment/(P.ell*P.config.D) ∧
      sourceProbabilityShiftCoefficient S.source.source.tuning.analytic.amp*Real.sqrt (P.tilt*P.ell)*P.level≤sourceOracleAccuracy*P.tolerance/3 ∧
      P.ell*((P.h*P.tolerance/2)^2/P.tilt)≤1 ∧ P.ell*(P.tilt*(2*Real.sqrt P.level)^2)≤1 ∧
      P.tilt*(P.Cmoment*P.config.D/regularTubeExponent)≤1 :=
  source_probability_scalar_margins S.source.source.tuning.hca S.source.source.tuning.analytic.amp_pos
    P.setup.step P.setup.dimension P.heta P.heta_one P.hh P.setup.confidence P.sigma_mul_ell S.reserve P.lower P.upper

theorem tolerance_pos : 0<P.tolerance := Real.sqrt_pos.2
  (mul_pos P.heta (zero_lt_one.trans_le P.scalar_margins.2.1))

theorem moment_constant_pos : 0<P.Cmoment :=
  (sourceProbability_constants_pos S.source.source.tuning.hca S.source.source.tuning.analytic.amp_pos).1

theorem covariance_level_one : 1≤P.Ccov*P.level := by
  have hc : 1≤P.Creg := (sourceRegularityCoefficient_bounds S.source.source.tuning.analytic.amp_pos).1
  have hC : 1≤P.Ccov := (by nlinarith only [hc] : 1≤16*P.Creg).trans (le_max_right _ _)
  exact one_le_mul_of_one_le_of_one_le hC P.scalar_margins.2.1

theorem shift_scale : (posteriorShiftErrorConstant regularTubeExponent P.Cmoment+1)*
    Real.sqrt (P.tilt*P.ell)*(P.Ccov*P.level)≤sourceOracleAccuracy*P.tolerance/3 := by
  have hs := P.scalar_margins.2.2.2.2.1
  convert hs using 1
  dsimp only [Cmoment,Ccov,Creg,sourceProbabilityShiftCoefficient]
  ring

theorem meanOracle_measurable : Measurable (Function.uncurry P.meanOracle) :=
  SqrtDiffusion.Oracle.measurable_normalizedField P.score_measurable

theorem meanOracle_measurable_at (u : ℝ) : Measurable (P.meanOracle u) :=
  P.meanOracle_measurable.comp (measurable_const.prodMk measurable_id)

theorem cache_measurable : Measurable P.cache := P.meanOracle_measurable_at P.s

theorem position_measurable (i : Fin P.nodeCount) : Measurable (P.position i) :=
  measurable_sourceFiniteTapePosition P.mesh P.s P.tilt id P.cache measurable_id P.cache_measurable P.meanOracle
    P.meanOracle_measurable_at i.val

theorem reference_measurable (i : Fin P.nodeCount) : Measurable (P.reference i) :=
  (source_exact_reference_law prior (s:=P.s) P.hDprior P.moment P.hh (P.nodeTime_mem i)).1.comp measurable_fst

theorem reference_nominal (i : Fin P.nodeCount) :
    (P.prefixLaw i).map (P.reference i)≤SqrtDiffusion.Channel.outputLaw prior (P.s+P.nodeTime i) := by
  let ref := fun z => exactElapsed prior P.hDprior P.moment (le_add_of_nonneg_right (a:=P.s) P.hh.le) z (P.nodeTime i)
  have hr := source_exact_reference_law prior (s:=P.s) P.hDprior P.moment P.hh (P.nodeTime_mem i)
  have hbound := tape_nominal_map_le (SqrtDiffusion.Channel.outputLaw prior P.s) (stdGaussian E) ref hr.1
    (univ : Set (E×(Fin i.val → E)))
  rw [Measure.restrict_univ,hr.2] at hbound
  exact hbound

theorem anchor_measurable (i : Fin P.nodeCount) : Measurable (P.anchor i) :=
  (show Continuous (fun x : E => Real.exp (P.nodeTime i) • x) from by fun_prop).measurable.comp
    (P.cache_measurable.comp measurable_fst)

theorem gate_measurable (i : Fin P.nodeCount) : MeasurableSet (P.gate i) :=
  measurableSet_sourceNumericalGate prior _ _ _ _ _ _ _ _ _ _ _ (P.reference_measurable i) (P.position_measurable i) (P.anchor_measurable i)

theorem risk_at {u : ℝ} (hu : u≤-Real.log P.delta/2) :
    (∫⁻ y,ENNReal.ofReal (‖P.meanOracle u y-SqrtDiffusion.Channel.posteriorMean prior u y‖^2)
      ∂SqrtDiffusion.Channel.outputLaw prior u)≤ENNReal.ofReal (P.esc^2) :=
  posteriorScoreError_le_of_heatScoreRisk P.hdelta hu P.risk

end SqrtDiffusion.CurrentUpper.SourceQueryProblem
