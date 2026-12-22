import SqrtDiffusion.CurrentUpper.SourceQueryGateCover

/-! Per-node and first-error bounds for the literal independent source tape. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Oracle
open scoped ENNReal BigOperators

theorem source_shift_tail_le_exponential {ell : ℝ} (hell : 0≤ell) :
    ENNReal.ofReal (3:ℝ)^(-ell)≤ENNReal.ofReal (Real.exp (-ell/8)) := by
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num : (0:ℝ)<3)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
  apply Real.exp_le_exp.2
  have hl : (1/8:ℝ)≤Real.log 3 :=
    (by linarith only [Real.log_two_gt_d9] : (1/8:ℝ)≤Real.log 2).trans
      (Real.log_le_log (by norm_num) (by norm_num))
  nlinarith only [mul_le_mul_of_nonneg_right hl hell]

namespace SourceQueryProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)
local notation "E" => EuclideanSpace ℝ (Fin d)

def ratio : ℝ≥0∞ := ENNReal.ofReal (P.esc^2)/ENNReal.ofReal ((sourceOracleAccuracy*P.tolerance)^2)
def nodeBudget : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-P.ell/8))+ENNReal.ofReal (3:ℝ)^(-P.ell)+
    ENNReal.ofReal (gaussianComparisonConstant 1)*P.ratio

theorem node_budget (i : Fin P.nodeCount) :
    (((P.prefixLaw i).restrict (P.gate i)).prod (stdGaussian E))
      (sourceTapeBad prior P.mesh P.s P.tilt sourceOracleAccuracy P.tolerance id P.cache P.meanOracle i)≤P.nodeBudget := by
  have htheta : 0<sourceOracleAccuracy*P.tolerance := mul_pos sourceOracleAccuracy_margins.1 P.tolerance_pos
  have htime : P.s+P.nodeTime i+Real.log (queryScale P.tilt)≤-Real.log P.delta/2 :=
    (P.queriedTime_le_end i).trans P.endTime
  have hb := source_node_gate_error_bound (P.prefixLaw i) prior (P.s+P.nodeTime i) (Cflat:=1)
    P.scalar_margins.1 P.ell_two regularTube_constants_pos.2.1 P.moment_constant_pos.le P.setup.dimension
    P.covariance_level_one htheta (P.reference i) (P.position i) (P.anchor i)
    (P.reference_measurable i) (P.position_measurable i) (P.anchor_measurable i) (P.reference_nominal i)
    P.scalar_margins.2.2.2.1 P.shift_scale
    (P.meanOracle (P.s+P.nodeTime i+Real.log (queryScale P.tilt))) (P.meanOracle_measurable_at _)
    (P.risk_at htime)
  have hbad : sourceTapeBad prior P.mesh P.s P.tilt sourceOracleAccuracy P.tolerance id P.cache P.meanOracle i=
      {p : (E×(Fin i.val → E))×E | 2*(sourceOracleAccuracy*P.tolerance)<‖(queryScale P.tilt)⁻¹ •
        P.meanOracle (P.s+P.nodeTime i+Real.log (queryScale P.tilt))
          (estimateQuery P.tilt (P.position i p.1) (P.anchor i p.1) p.2)-
        SqrtDiffusion.Channel.posteriorMean prior (P.s+P.nodeTime i) (P.position i p.1)‖} := by
    ext p
    change (2*sourceOracleAccuracy*P.tolerance<‖sourceTapeValue P.mesh P.s P.tilt id P.cache P.meanOracle i.val p-
      SqrtDiffusion.Channel.posteriorMean prior (P.s+P.nodeTime i) (P.position i p.1)‖) ↔ _
    unfold sourceTapeValue
    rw [nodeQueryPoint_eq_estimateQuery]
    simp only [mul_assoc]
    rfl
  rw [hbad]
  have hmass : ((P.prefixLaw i).restrict (P.gate i)) univ≤1 :=
    (Measure.restrict_le_self _).trans_eq (measure_univ (μ:=P.prefixLaw i))
  have hfactor : ((P.prefixLaw i).restrict (P.gate i)) univ*
      (ENNReal.ofReal (Real.exp (-gaussianComparisonRate 1*P.ell))+ENNReal.ofReal (3:ℝ)^(-P.ell))≤
      ENNReal.ofReal (Real.exp (-P.ell/8))+ENNReal.ofReal (3:ℝ)^(-P.ell) := by
    have hh := mul_le_mul_of_nonneg_right hmass (by positivity : 0≤ENNReal.ofReal (Real.exp (-gaussianComparisonRate 1*P.ell))+ENNReal.ofReal (3:ℝ)^(-P.ell))
    have he : -gaussianComparisonRate 1*P.ell=-P.ell/8 := by norm_num [gaussianComparisonRate]; ring
    simpa only [one_mul,he] using hh
  exact hb.trans (add_le_add hfactor le_rfl)

/-- Exact first-error sum on the real Jm-coordinate source tape. The
regular-start event is used only pointwise in the numerical-gate cover. -/
theorem query_failure_sum : P.law P.failure≤P.ratio+∑ _ : Fin P.nodeCount,P.nodeBudget := by
  have hbound := source_query_accuracy_from_numerical_gates (SqrtDiffusion.Channel.outputLaw prior P.s) prior
    P.mesh P.s P.tilt sourceOracleAccuracy P.tolerance id P.cache measurable_id P.cache_measurable P.meanOracle P.meanOracle_measurable_at
    (Prod.fst ⁻¹' P.regular) P.gate P.gate_measurable (fun _ : Fin P.nodeCount => P.nodeBudget)
    (fun i p hp hacc => P.gate_cover i p hp hacc) P.node_budget
  have hstart : (SqrtDiffusion.Channel.outputLaw prior P.s) (sourceTapeStart prior P.s sourceOracleAccuracy P.tolerance id P.cache)ᶜ≤P.ratio := by
    have htime : P.s≤-Real.log P.delta/2 := (le_add_of_nonneg_right P.hh.le).trans P.endTime
    have ht := source_anchor_tail prior P.s P.cache P.cache_measurable
      (mul_pos sourceOracleAccuracy_margins.1 P.tolerance_pos) (P.risk_at htime)
    simpa only [sourceTapeStart,Set.compl_ofPred,Set.mem_ofPred_eq,not_le,id_eq,ratio] using ht
  have hN : P.mesh.startup+P.nodeCount=(P.config.Jp+1)*P.config.m := by
    change P.config.m+P.config.Jp*P.config.m=(P.config.Jp+1)*P.config.m
    ring
  have heq : P.failure=Prod.fst ⁻¹' P.regular∩{p | ¬sourceAccurateBefore P.mesh P.s sourceOracleAccuracy P.tolerance p.1 (P.cache p.1)
      (sourceGaussianValue P.mesh P.s P.tilt (P.cache p.1) (sourceFiniteNoise p.2) P.meanOracle)
      (SqrtDiffusion.Channel.posteriorMean prior) (P.mesh.startup+P.nodeCount)} := by rw [hN]; rfl
  simp only [id_eq] at hbound
  rw [← heq] at hbound
  exact hbound.trans (add_le_add hstart le_rfl)

end SourceQueryProblem
end SqrtDiffusion.CurrentUpper
