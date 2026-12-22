import SqrtDiffusion.CurrentUpper.PredictorGuarantee
import SqrtDiffusion.CurrentUpper.SourceNumericalGate

/-! Late physical reserves for source node accuracy, chosen after the
analytic, mesh and tilt constants and before any problem data. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath

def sourceProbabilityMomentConstant (amp : ℝ) : ℝ :=
  max 9 (regularTubeConstant (sourceRegularityCoefficient amp))

def sourceProbabilityShiftCoefficient (amp : ℝ) : ℝ :=
  (posteriorShiftErrorConstant regularTubeExponent (sourceProbabilityMomentConstant amp)+1)*
    regularTubeConstant (sourceRegularityCoefficient amp)

def sourceProbabilityReserve (ca amp : ℝ) : ℝ :=
  min (predictorPhysicalReserve amp)
    (min ca (min (1/(16*ca))
      (min (regularTubeExponent/(sourceProbabilityMomentConstant amp*ca))
        (min (posteriorShiftPrecisionConstant regularTubeExponent (sourceProbabilityMomentConstant amp)/ca)
          (sourceOracleAccuracy^2/(36*(sourceProbabilityShiftCoefficient amp)^2*ca))))))

theorem sourceProbability_constants_pos {ca amp : ℝ} (hca : 0<ca) (hamp : 0<amp) :
    0<sourceProbabilityMomentConstant amp ∧ 0<sourceProbabilityShiftCoefficient amp ∧
      0<sourceProbabilityReserve ca amp := by
  have hc : 0<regularTubeExponent := regularTube_constants_pos.2.1
  have hC : 0<sourceProbabilityMomentConstant amp := (by norm_num : (0:ℝ)<9).trans_le (le_max_left _ _)
  have hreg := (sourceRegularityCoefficient_bounds hamp).1
  have hTube : 0<regularTubeConstant (sourceRegularityCoefficient amp) :=
    (mul_pos (by norm_num : (0:ℝ)<16) (zero_lt_one.trans_le hreg)).trans_le (le_max_right _ _)
  have hB : 0<sourceProbabilityShiftCoefficient amp := mul_pos
    (by have he := posteriorShiftErrorConstant_pos (C:=sourceProbabilityMomentConstant amp) hc; linarith only [he]) hTube
  have hprec := posteriorShiftPrecisionConstant_pos (C:=sourceProbabilityMomentConstant amp) hc
  have hor := sourceOracleAccuracy_margins.1
  refine ⟨hC,hB,?_⟩
  unfold sourceProbabilityReserve
  exact lt_min (predictorPhysicalReserve_pos hamp) (lt_min hca (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))

structure SourceProbabilityCalibration where
  source : SourcePredictorCalibration
  reserve : source.source.tuning.sigmaScale≤sourceProbabilityReserve
    source.source.tuning.ca source.source.tuning.analytic.amp

theorem SourceProbabilityCalibration.physical (S : SourceProbabilityCalibration) :
    S.source.source.tuning.sigmaScale≤predictorPhysicalReserve S.source.source.tuning.analytic.amp :=
  S.reserve.trans (min_le_left _ _)

/-- A single source calibration satisfies all node-accuracy and previous
local-step reserves before the dimension, prior, accuracies or score field. -/
theorem exists_sourceProbabilityCalibration : Nonempty SourceProbabilityCalibration := by
  obtain ⟨T,_⟩ := exists_sourcePredictorTuning_below (by norm_num : (0:ℝ)<1)
  let room := min (sourceProbabilityReserve T.tuning.ca T.tuning.analytic.amp)
    (min (nativeBankSmallA/4) (min (nativeBankSmallB/4) ((1/16200000:ℝ)^2/16)))
  have hroom : 0<room := lt_min
    (sourceProbability_constants_pos T.tuning.hca T.tuning.analytic.amp_pos).2.2
    (lt_min (div_pos nativeBankSmallA_pos (by norm_num))
      (lt_min (div_pos nativeBankSmallB_pos (by norm_num)) (by norm_num)))
  let step := min T.tuning.analytic.step (4*room/paperFixedSpacing)
  have hsp : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  have hs : 0<step := lt_min T.tuning.analytic.step_pos (by positivity)
  let Q := shrinkSourcePredictorTuning T hs (min_le_left _ _)
  have hQ : Q.tuning.sigmaScale≤room := by
    have ht := (le_div_iff₀ hsp).1 (min_le_right T.tuning.analytic.step (4*room/paperFixedSpacing))
    change paperFixedSpacing*step/4≤room
    nlinarith only [ht]
  have hprob : Q.tuning.sigmaScale≤sourceProbabilityReserve Q.tuning.ca Q.tuning.analytic.amp :=
    hQ.trans (min_le_left _ _)
  have hrest := hQ.trans (min_le_right _ _)
  have hA := hrest.trans (min_le_left _ _)
  have hB := hrest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP := hrest.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C,_,_,hC⟩ := Q.tuning.nativeTable.choose_absolute_confidence 17 1 paperFixedSpacing 0 0
  exact ⟨⟨⟨Q,by linarith only [hA],by linarith only [hB],by linarith only [hP],C,hC⟩,hprob⟩⟩

end SqrtDiffusion.CurrentUpper
