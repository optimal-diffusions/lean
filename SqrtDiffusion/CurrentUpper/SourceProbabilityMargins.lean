import SqrtDiffusion.CurrentUpper.SourceProbabilityCalibration

/-! Scalar source node-probability gates from admissibility and one late
physical reserve. No probabilistic event is an assumption here. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper

theorem source_probability_scalar_margins {ca amp σ cSigma D η h ell : ℝ}
    (hca : 0<ca) (hamp : 0<amp) (hσ : 0<σ) (hD : 1≤D) (hη : 0<η) (hη1 : η≤1)
    (hh : 0<h) (hell : 1≤ell) (hσell : σ*ell=cSigma)
    (hreserve : cSigma≤sourceProbabilityReserve ca amp)
    (hlo : σ/(2*D)≤h) (hhi : h≤σ/max (Real.sqrt D) (η*D)) :
    let lev := 4*σ/h
    let εh := Real.sqrt (η*lev)
    let a := ca*η*h
    let C := sourceProbabilityMomentConstant amp
    let B := sourceProbabilityShiftCoefficient amp
    0<a ∧ 1≤lev ∧ lev≤8*D ∧
      a≤posteriorShiftPrecisionConstant regularTubeExponent C/(ell*D) ∧
      B*Real.sqrt (a*ell)*lev≤sourceOracleAccuracy*εh/3 ∧
      ell*((h*εh/2)^2/a)≤1 ∧ ell*(a*(2*Real.sqrt lev)^2)≤1 ∧
      a*(C*D/regularTubeExponent)≤1 := by
  intro lev εh a C B
  have hc := regularTube_constants_pos.2.1
  have hconst := sourceProbability_constants_pos hca hamp
  have hC : 0<C := hconst.1
  have hB : 0<B := hconst.2.1
  have hcor := sourceOracleAccuracy_margins.1
  have hell0 : 0<ell := zero_lt_one.trans_le hell
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hphys : cSigma≤predictorPhysicalReserve amp := hreserve.trans (min_le_left _ _)
  have hrest := hreserve.trans (min_le_right _ _)
  have hcaRes : cSigma≤ca := hrest.trans (min_le_left _ _)
  have hrest₂ := hrest.trans (min_le_right _ _)
  have hproxyRes : cSigma≤1/(16*ca) := hrest₂.trans (min_le_left _ _)
  have hrest₃ := hrest₂.trans (min_le_right _ _)
  have htraceRes : cSigma≤regularTubeExponent/(C*ca) := hrest₃.trans (min_le_left _ _)
  have hrest₄ := hrest₃.trans (min_le_right _ _)
  have hprecRes : cSigma≤posteriorShiftPrecisionConstant regularTubeExponent C/ca := hrest₄.trans (min_le_left _ _)
  have hshiftRes : cSigma≤sourceOracleAccuracy^2/(36*B^2*ca) := hrest₄.trans (min_le_right _ _)
  have hsigmac : σ≤cSigma := by rw [← hσell]; exact le_mul_of_one_le_right hσ.le hell
  have hcSigma : 0<cSigma := hσ.trans_le hsigmac
  have hpars := admissible_parameter_margins hσ hD0 hell0.le hlo hhi
  have hlev : 1≤lev := by
    have hroot : 1≤Real.sqrt D := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD
    have hhlev := hpars.2.2.2.1
    nlinarith only [hhlev,hroot]
  have hlev0 : 0≤lev := zero_le_one.trans hlev
  have hlevD : lev≤8*D := hpars.2.2.2.2
  have hhl : h*lev=4*σ := by dsimp only [lev]; field_simp
  have ha : 0<a := by dsimp only [a]; positivity
  have heps : εh^2=η*lev := Real.sq_sqrt (mul_nonneg hη.le hlev0)
  have hηhD : h*(η*D)≤σ := by
    have hmax : 0<max (Real.sqrt D) (η*D) := (Real.sqrt_pos.2 hD0).trans_le (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le).trans ((le_div_iff₀ hmax).1 hhi)
  have haellD : a*ell*D≤ca*cSigma := by
    calc
      a*ell*D=ca*ell*(h*(η*D)) := by dsimp only [a]; ring
      _≤ca*ell*σ := mul_le_mul_of_nonneg_left hηhD (by positivity)
      _=ca*cSigma := by rw [← hσell]; ring
  have hprec : a≤posteriorShiftPrecisionConstant regularTubeExponent C/(ell*D) := by
    apply (le_div_iff₀ (mul_pos hell0 hD0)).2
    have hr := (le_div_iff₀ hca).1 hprecRes
    nlinarith only [haellD,hr]
  have hshift : B*Real.sqrt (a*ell)*lev≤sourceOracleAccuracy*εh/3 := by
    have hr := (le_div_iff₀ (show 0<36*B^2*ca by positivity)).1 hshiftRes
    have hs : (B*Real.sqrt (a*ell)*lev)^2=
        4*B^2*ca*cSigma*εh^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg ha.le hell0.le),heps,← hσell]
      dsimp only [a,lev]
      field_simp
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [hs]
    have hb := mul_le_mul_of_nonneg_right hr (sq_nonneg εh)
    nlinarith only [hb]
  have hdispl : ell*((h*εh/2)^2/a)≤1 := by
    have he : ell*((h*εh/2)^2/a)=cSigma/ca := by
      rw [div_pow,mul_pow,heps,← hσell]
      dsimp only [a,lev]
      field_simp
      ring
    rw [he]
    exact (div_le_one hca).2 hcaRes
  have hproxy : ell*(a*(2*Real.sqrt lev)^2)≤1 := by
    rw [mul_pow,Real.sq_sqrt hlev0]
    have he : ell*(a*(2^2*lev))=16*ca*η*cSigma := by
      dsimp only [a,lev]
      rw [← hσell]
      field_simp
      ring
    rw [he]
    have hr := (le_div_iff₀ (show 0<16*ca by positivity)).1 hproxyRes
    have hm := mul_le_mul_of_nonneg_right hη1 (show 0≤16*ca*cSigma by positivity)
    nlinarith only [hr,hm]
  have htrace : a*(C*D/regularTubeExponent)≤1 := by
    have haD : a*D≤ca*σ := by
      have ht := mul_le_mul_of_nonneg_left hηhD hca.le
      dsimp only [a]
      nlinarith only [ht]
    have hr := (le_div_iff₀ (mul_pos hC hca)).1 htraceRes
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hc).2
    have hbound := (mul_le_mul_of_nonneg_right haD hC.le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsigmac hca.le) hC.le)
    nlinarith only [hbound,hr]
  exact ⟨ha,hlev,hlevD,hprec,hshift,hdispl,hproxy,htrace⟩

end SqrtDiffusion.CurrentUpper
