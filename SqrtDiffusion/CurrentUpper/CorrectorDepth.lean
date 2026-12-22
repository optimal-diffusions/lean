import SqrtDiffusion.CurrentUpper.ClippingScalar

/-! The literal source depth ceil(2 ell) satisfies the actual parametrix
smallness gate and endpoint TV scale under the already fixed calibration. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper

theorem source_corrector_depth {ca amp σ cSigma eta h ell : ℝ}
    (hamp : 0<amp) (hσ : 0<σ) (heta : 0<eta) (hh : 0<h) (hell : 4≤ell)
    (hσell : σ*ell=cSigma) (hreserve : cSigma≤sourceDriftReserve ca amp) :
    let R:=(256:ℝ)*Real.sqrt (eta*(4*σ/h))
    let n:=Nat.ceil (2*ell)
    1≤n ∧ h*R^2/eta*((n+1:ℕ):ℝ)≤1/128 ∧
      (1/2:ℝ)^(n+1)≤(2:ℝ)^(-ell) := by
  intro R n
  let B:=sourceProbabilityShiftCoefficient amp
  let Ccov:=regularTubeConstant (sourceRegularityCoefficient amp)
  have hCov : 2032≤sourceCovarianceCoefficient:=by
    norm_num [sourceCovarianceCoefficient,SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins.velCoeff]
  have hReg : 2048≤sourceRegularityCoefficient amp:=by
    have H:=(sourceRegularityCoefficient_bounds hamp).2.1
    linarith only [H,hamp,hCov]
  have hCcov : 32768≤Ccov:=by
    have H : 16*sourceRegularityCoefficient amp≤Ccov:=le_max_right _ _
    linarith only [H,hReg]
  have hE:=posteriorShiftErrorConstant_pos (C:=sourceProbabilityMomentConstant amp) regularTube_constants_pos.2.1
  have hB : 32768≤B := by
    have H:=mul_nonneg hE.le (by linarith only [hCcov] : 0≤Ccov)
    dsimp only [B,sourceProbabilityShiftCoefficient,Ccov] at *
    nlinarith only [H,hCcov]
  have hB0 : 0<B:=by linarith only [hB]
  have hc0 : 0≤cSigma:=by rw [← hσell]; positivity
  have hbudget : cSigma*(16*B^2)≤1:=by
    have H:=hreserve.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (le_div_iff₀ (show 0<16*B^2 by positivity)).mp H
  have hsq : (32768:ℝ)^2≤B^2:=pow_le_pow_left₀ (by norm_num) hB 2
  have hlarge : 128*12*(256:ℝ)^2≤16*B^2:=by nlinarith only [hsq]
  have hsmall:=mul_le_mul_of_nonneg_left hlarge hc0
  have hceil : (n:ℝ)<2*ell+1:=Nat.ceil_lt_add_one (by linarith only [hell] : 0≤2*ell)
  have hceilLow : 2*ell≤(n:ℝ):=Nat.le_ceil _
  have hn : 1≤n:=by exact_mod_cast (by linarith only [hceilLow,hell] : (1:ℝ)≤(n:ℝ))
  have hnUpper : ((n+1:ℕ):ℝ)≤3*ell:=by push_cast; linarith only [hceil,hell]
  have hratio : h*R^2/eta=4*(256:ℝ)^2*σ := by
    dsimp only [R]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨hn,?_,?_⟩
  · rw [hratio]
    have H:=mul_le_mul_of_nonneg_left hnUpper (show 0≤4*(256:ℝ)^2*σ by positivity)
    have he : (4*(256:ℝ)^2*σ)*(3*ell)=12*(256:ℝ)^2*cSigma:=by rw [← hσell]; ring
    rw [he] at H
    nlinarith only [H,hsmall,hbudget]
  · have hhalf : (1/2:ℝ)^(n+1)=(2:ℝ)^(-((n+1:ℕ):ℝ)) := by
      rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,one_div_pow]
      exact one_div _
    rw [hhalf]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    push_cast
    linarith only [hceilLow,hell]

end SqrtDiffusion.CurrentUpper
