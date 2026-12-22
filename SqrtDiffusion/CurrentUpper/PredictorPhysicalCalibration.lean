import SqrtDiffusion.CurrentUpper.PredictorCalibration
import SqrtDiffusion.CurrentUpper.RegularTube

/-! Install later physical reserves while preserving the fixed analytic
moment coefficient and every numerical mesh constant. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.SinglePath

/-- Shrink only the physical analytic step. All mesh and tilt constants,
including the common moment coefficient, retain their original values. -/
def shrinkSourcePredictorTuning (T : SourcePredictorTuning) {step : ℝ}
    (hstep : 0<step) (hle : step≤T.tuning.analytic.step) : SourcePredictorTuning :=
  { tuning :=
      { T.tuning with
        analytic := shrinkPaperSchedule T.tuning.analytic hstep hle (by norm_num [paperFixedSpacing])
        localMargins := paperCommonLocalMargins_shrink T.tuning.localMargins T.tuning.hca
          (by norm_num) hstep hle
        stepHalf := hle.trans T.tuning.stepHalf
        clipSmall := (mul_le_mul_of_nonneg_left hle (by positivity)).trans T.tuning.clipSmall
        confSmall := (mul_le_mul_of_nonneg_left hle (by norm_num [paperFixedSpacing])).trans T.tuning.confSmall }
    cmreg := T.cmreg
    startup := T.startup
    order := T.order }

/-- The final physical reserve can depend on the already fixed analytic
coefficient, without creating any circular choice of the mesh constants. -/
theorem exists_sourcePredictorTuning_with_reserve (reserve : ℝ → ℝ)
    (hreserve : ∀ amp,0<amp → 0<reserve amp) :
    ∃ T : SourcePredictorTuning,T.tuning.sigmaScale≤reserve T.tuning.analytic.amp := by
  obtain ⟨T,_⟩ := exists_sourcePredictorTuning_below (by norm_num : (0:ℝ)<1)
  let step := min T.tuning.analytic.step (4*reserve T.tuning.analytic.amp/paperFixedSpacing)
  have hsp : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  have hs : 0<step := lt_min T.tuning.analytic.step_pos
    (div_pos (mul_pos (by norm_num) (hreserve _ T.tuning.analytic.amp_pos)) hsp)
  let Q := shrinkSourcePredictorTuning T hs (min_le_left _ _)
  refine ⟨Q,?_⟩
  have ht := (le_div_iff₀ hsp).1 (min_le_right T.tuning.analytic.step
    (4*reserve T.tuning.analytic.amp/paperFixedSpacing))
  change paperFixedSpacing*step/4≤reserve T.tuning.analytic.amp
  nlinarith only [ht]

/-- Positive late physical room for both the full posterior tube and the
source drift-stability inequality. -/
def predictorPhysicalReserve (amp : ℝ) : ℝ :=
  let Creg := sourceRegularityCoefficient amp
  let C1 := regularTubeConstant Creg
  min eulerNeighborhoodTime
    (min (1/(184*C1)) (regularTubeRadius/(2*Real.sqrt regularTubeBudget)))

theorem predictorPhysicalReserve_pos {amp : ℝ} (hamp : 0<amp) :
    0<predictorPhysicalReserve amp := by
  have hC := (sourceRegularityCoefficient_bounds hamp).1
  have hC1 : 0<regularTubeConstant (sourceRegularityCoefficient amp) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (zero_lt_one.trans_le hC)) (le_max_right _ _)
  have hK : 0<regularTubeBudget := zero_lt_one.trans_le regularTube_constants_pos.1
  exact lt_min eulerNeighborhood_constants_pos.1 (lt_min (by positivity)
    (div_pos regularTube_constants_pos.2.2 (mul_pos (by norm_num) (Real.sqrt_pos.2 hK))))

/-- One calibration, fixed before all problem data, satisfies the literal
numerical, selector and full-ball physical reserves simultaneously. -/
theorem exists_sourcePredictorCalibration_physical :
    ∃ S : SourcePredictorCalibration,
      S.source.tuning.sigmaScale≤predictorPhysicalReserve S.source.tuning.analytic.amp := by
  let reserve := fun amp => min (predictorPhysicalReserve amp)
    (min (nativeBankSmallA/4) (min (nativeBankSmallB/4) ((1/16200000:ℝ)^2/16)))
  have hr : ∀ amp,0<amp → 0<reserve amp := by
    intro amp hamp
    exact lt_min (predictorPhysicalReserve_pos hamp)
      (lt_min (div_pos nativeBankSmallA_pos (by norm_num))
        (lt_min (div_pos nativeBankSmallB_pos (by norm_num)) (by norm_num)))
  obtain ⟨T,hT⟩ := exists_sourcePredictorTuning_with_reserve reserve hr
  have hphys := hT.trans (min_le_left _ _)
  have hrest := hT.trans (min_le_right _ _)
  have hA := hrest.trans (min_le_left _ _)
  have hB := hrest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP := hrest.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C,_,_,hC⟩ := T.tuning.nativeTable.choose_absolute_confidence 17 1 paperFixedSpacing 0 0
  exact ⟨⟨T,by linarith only [hA],by linarith only [hB],by linarith only [hP],C,hC⟩,hphys⟩

end SqrtDiffusion.CurrentUpper
