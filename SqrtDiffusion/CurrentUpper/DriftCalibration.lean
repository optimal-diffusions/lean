import SqrtDiffusion.CurrentUpper.SourceProbabilityMargins

/-! One later physical reserve also covers the corrector's weak observation.
All prior node-accuracy and mesh choices are preserved. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath

def sourceDriftReserve (ca amp : ℝ) : ℝ :=
  min (sourceProbabilityReserve ca amp)
    (min (posteriorShiftPrecisionConstant regularTubeExponent (sourceProbabilityMomentConstant amp)/4)
      (1/(16*(sourceProbabilityShiftCoefficient amp)^2)))

theorem sourceDriftReserve_pos {ca amp : ℝ} (hca : 0<ca) (hamp : 0<amp) :
    0<sourceDriftReserve ca amp := by
  have h:=sourceProbability_constants_pos hca hamp
  have hp:=posteriorShiftPrecisionConstant_pos (C:=sourceProbabilityMomentConstant amp)
    regularTube_constants_pos.2.1
  have hB:=h.2.1
  exact lt_min h.2.2 (lt_min (by positivity) (by positivity))

structure SourceDriftCalibration where
  source : SourceProbabilityCalibration
  reserve : source.source.source.tuning.sigmaScale≤sourceDriftReserve
    source.source.source.tuning.ca source.source.source.tuning.analytic.amp

theorem exists_sourceDriftCalibration : Nonempty SourceDriftCalibration := by
  obtain ⟨T,_⟩:=exists_sourcePredictorTuning_below (by norm_num : (0:ℝ)<1)
  let room:=min (sourceDriftReserve T.tuning.ca T.tuning.analytic.amp)
    (min (nativeBankSmallA/4) (min (nativeBankSmallB/4) ((1/16200000:ℝ)^2/16)))
  have hroom : 0<room:=lt_min (sourceDriftReserve_pos T.tuning.hca T.tuning.analytic.amp_pos)
    (lt_min (div_pos nativeBankSmallA_pos (by norm_num))
      (lt_min (div_pos nativeBankSmallB_pos (by norm_num)) (by norm_num)))
  let step:=min T.tuning.analytic.step (4*room/paperFixedSpacing)
  have hsp : 0<paperFixedSpacing:=by norm_num [paperFixedSpacing]
  have hs : 0<step:=lt_min T.tuning.analytic.step_pos (by positivity)
  let Q:=shrinkSourcePredictorTuning T hs (min_le_left _ _)
  have hQ : Q.tuning.sigmaScale≤room := by
    have ht:=(le_div_iff₀ hsp).1 (min_le_right T.tuning.analytic.step (4*room/paperFixedSpacing))
    change paperFixedSpacing*step/4≤room
    nlinarith only [ht]
  have hd : Q.tuning.sigmaScale≤sourceDriftReserve Q.tuning.ca Q.tuning.analytic.amp:=
    hQ.trans (min_le_left _ _)
  have hrest:=hQ.trans (min_le_right _ _)
  have hA:=hrest.trans (min_le_left _ _)
  have hB:=hrest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP:=hrest.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C,_,_,hC⟩:=Q.tuning.nativeTable.choose_absolute_confidence 17 1 paperFixedSpacing 0 0
  exact ⟨⟨⟨⟨Q,by linarith only [hA],by linarith only [hB],by linarith only [hP],C,hC⟩,
    hd.trans (min_le_left _ _)⟩,hd⟩⟩

/-- Both shift gates follow from admissibility and the fixed reserve. -/
theorem source_drift_scalar_margins {ca amp σ cSigma D eta h ell a : ℝ}
    (hca : 0<ca) (hamp : 0<amp) (hσ : 0<σ) (hD : 1≤D) (heta : 0<eta)
    (hh : 0<h) (hell : 1≤ell) (hσell : σ*ell=cSigma)
    (hreserve : cSigma≤sourceDriftReserve ca amp)
    (hhi : h≤σ/max (Real.sqrt D) (eta*D)) (ha0 : 0≤a) (ha : a≤4*eta*h) :
    let lev:=4*σ/h
    let eps:=Real.sqrt (eta*lev)
    let C:=sourceProbabilityMomentConstant amp
    let B:=sourceProbabilityShiftCoefficient amp
    a≤posteriorShiftPrecisionConstant regularTubeExponent C/(ell*D) ∧
      B*Real.sqrt (a*ell)*lev≤eps := by
  intro lev eps C B
  have hc:=sourceProbability_constants_pos hca hamp
  have hB : 0<B:=hc.2.1
  have hD0 : 0<D:=zero_lt_one.trans_le hD
  have hell0 : 0<ell:=zero_lt_one.trans_le hell
  have hmax : 0<max (Real.sqrt D) (eta*D):=(Real.sqrt_pos.mpr hD0).trans_le (le_max_left _ _)
  have hηhD : h*(eta*D)≤σ:=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le).trans ((le_div_iff₀ hmax).mp hhi)
  have haellD : a*ell*D≤4*cSigma := by
    have H:=mul_le_mul_of_nonneg_right ha (mul_nonneg hell0.le hD0.le)
    have H':=mul_le_mul_of_nonneg_left hηhD (show 0≤4*ell by positivity)
    rw [← hσell]
    nlinarith only [H,H']
  have hprec:=hreserve.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbound:=hreserve.trans ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · apply (le_div_iff₀ (mul_pos hell0 hD0)).mpr
    nlinarith only [haellD,hprec]
  · have hlev0 : 0≤lev:=by dsimp [lev]; positivity
    have heps : eps^2=eta*lev:=Real.sq_sqrt (mul_nonneg heta.le hlev0)
    have hhl : h*lev=4*σ:=by dsimp [lev]; field_simp
    have H:=mul_le_mul_of_nonneg_right ha (show 0≤B^2*ell*lev^2 by positivity)
    have H' : (B*Real.sqrt (a*ell)*lev)^2≤16*B^2*cSigma*eps^2 := by
      have hre : 4*eta*h*(B^2*ell*lev^2)=16*B^2*cSigma*eps^2 := by
        calc
          _=4*eta*B^2*ell*lev*(h*lev) := by ring
          _=_ := by rw [hhl,heps,← hσell]; ring
      rw [hre] at H
      rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg ha0 hell0.le)]
      nlinarith only [H]
    have hb : 16*B^2*cSigma≤1 := by
      have H:=(le_div_iff₀ (show 0<16*B^2 by positivity)).mp hbound
      nlinarith only [H]
    have H'' := mul_le_mul_of_nonneg_right hb (sq_nonneg eps)
    nlinarith only [H',H'',show (0:ℝ)≤eps by exact Real.sqrt_nonneg _,
      show (0:ℝ)≤B*Real.sqrt (a*ell)*lev by positivity]

end SqrtDiffusion.CurrentUpper
