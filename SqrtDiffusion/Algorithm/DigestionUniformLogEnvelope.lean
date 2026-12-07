import SqrtDiffusion.Algorithm.DigestionPureSchedule

/-! Universal logarithmic reserves for the actual grid, with the analysis
dimension equal to four times the literal executable dimension. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

theorem Parameters.native_dimension_growth (p : Parameters) {d : ℕ}
    (hdsd : p.ds ≤ d) (hC : 0 ≤ p.Cstar) (hdExp : (d:ℝ) ≤ Real.exp (p.baseLog d)) :
    (p.config d).D ≤ (1+p.Cstar)*Real.exp (p.baseLog d) := by
  let L := p.baseLog d
  have hL := (by linarith only [Real.add_one_le_exp L] : L ≤ Real.exp L)
  have h := mul_le_mul_of_nonneg_left hL hC
  change p.ds+p.Cstar*L ≤ _
  nlinarith only [h,hdsd,hdExp]

/-- The regularity slack log(2+4D) stays below 2ell/Csp once the outer
confidence is chosen. The inner multiplier Csp is fixed first. -/
theorem native_retained_log_reserve {D C L Csp : ℝ}
    (hD : 1 ≤ D) (hE : D ≤ (1+C)*Real.exp L) (hL : (1/2:ℝ) ≤ L) (hsp : 1 ≤ Csp)
    (hC : 96*Csp^2 ≤ C) :
    Real.log (2+4*D) ≤ 2*(C*L/Csp) := by
  have hsp0 : 0 < Csp := zero_lt_one.trans_le hsp
  have hC1 : 1 ≤ C := by nlinarith only [hC,one_le_pow₀ (n:=2) hsp]
  have hCp : 0 < C := zero_lt_one.trans_le hC1
  have hS : 2+4*D ≤ 6*(1+C)*Real.exp L := by linarith only [hD,hE]
  have hOne : 0 < 6*(1+C) := by positivity
  have hlog := Real.log_le_log (show 0 < 2+4*D by positivity) hS
  rw [Real.log_mul hOne.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
  have hX := Real.pow_div_factorial_le_exp (C/(2*Csp)) (by positivity) 2
  norm_num at hX
  have hFactor : 6*(1+C) ≤ (C/(2*Csp))^2/2 := by
    have hh : (C/(2*Csp))^2/2 = C^2/(8*Csp^2) := by ring
    rw [hh]
    apply (le_div_iff₀ (by positivity)).2
    have hX := mul_le_mul_of_nonneg_right hC hCp.le
    have hY := mul_le_mul_of_nonneg_right hC1 (show 0 ≤ 48*Csp^2 by positivity)
    nlinarith only [hX,hY]
  have hBound : Real.log (6*(1+C)) ≤ C/(2*Csp) :=
    (Real.log_le_iff_le_exp hOne).2 (hFactor.trans hX)
  have hRC : Csp ≤ C := by
    have hsq : Csp ≤ Csp^2 := by nlinarith only [mul_le_mul_of_nonneg_right hsp hsp0.le]
    nlinarith only [hC,hsq,sq_nonneg Csp]
  have hCsp : 1 ≤ C/Csp := (le_div_iff₀ hsp0).2 (by simpa only [one_mul] using hRC)
  have hT : L+C/(2*Csp) ≤ 2*(C*L/Csp) := by
    have hA := mul_le_mul_of_nonneg_right hCsp (by linarith only [hL] : 0 ≤ L)
    have hB := mul_le_mul_of_nonneg_left hL (show 0 ≤ C/Csp by positivity)
    have hv : C/(2*Csp) = (C/Csp)*(1/2) := by ring
    have hu : C*L/Csp = (C/Csp)*L := by ring
    rw [hv,hu]
    nlinarith only [hA,hB]
  linarith only [hlog,hBound,hT]

theorem native_dyadic_depth_reserve {J : ℕ} {D ell : ℝ}
    (hD : 1 ≤ D) (hE : 1 ≤ ell) (hlog : Real.log D ≤ ell)
    (hJ : (J:ℝ) ≤ Real.logb 2 (2*Real.sqrt D)) :
    (J:ℝ)+1 ≤ 3*ell := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hB : Real.logb 2 (2*Real.sqrt D) ≤ 2*ell := by
    unfold Real.logb
    apply (div_le_iff₀ hlog2).2
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hD)).ne',
      Real.log_sqrt (zero_le_one.trans hD)]
    have hlow := mul_le_mul_of_nonneg_right hhalf (zero_le_one.trans hE)
    have hUp := mul_le_mul_of_nonneg_left hE hlog2.le
    nlinarith only [hlow,hUp,hlog]
  linarith only [hJ.trans hB,hE]

theorem Parameters.native_fine_grid_count_upper (p : Parameters) (d : ℕ)
    (g : p.GridSetup d) (hs : 0 < p.cSigma) :
    (p.gridCount d : ℝ) ≤ (1+1/p.cSigma)*(p.config d).D*(p.ell d)^2 := by
  let c := p.config d
  let T := c.b-c.a
  let e := p.ell d
  have hT0 := (sub_pos.mpr g.time).le
  have hD0 := zero_le_one.trans g.dimension
  have he0 := zero_le_one.trans g.confidence
  have hC : (p.gridCount d : ℝ) < T*c.D/c.sigma+1 := by
    change (⌈T*c.D/c.sigma⌉₊:ℝ) < _
    exact Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hT0 hD0) g.step.le)
  have hPrec : T*c.D/c.sigma ≤ c.D*e^2/p.cSigma := by
    change T*c.D/(p.cSigma/e) ≤ _
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith only [mul_le_mul_of_nonneg_right g.horizon (show 0 ≤ c.D*e by positivity)]
  have hX := one_le_mul_of_one_le_of_one_le g.dimension (one_le_pow₀ (n:=2) g.confidence)
  change (p.gridCount d : ℝ) ≤ (1+1/p.cSigma)*c.D*e^2
  calc
    _ ≤ c.D*e^2/p.cSigma+1 := hC.le.trans (add_le_add_left hPrec 1)
    _ ≤ c.D*e^2/p.cSigma+c.D*e^2 := by linarith only [hX]
    _ = _ := by ring

theorem native_timeout_numerical_polynomial {N J : ℕ} {F D ell Cp Csp : ℝ}
    (hF : 0 ≤ F) (hD : 1 ≤ D) (hE : 1 ≤ ell) (hCp : 1 ≤ Cp) (hsp : 1 ≤ Csp)
    (hN : (N:ℝ) ≤ F*D*ell^2) (hJ : (J:ℝ)+1 ≤ 3*ell) :
    ((N*(J+1):ℕ):ℝ)*(2*((2+6*(Real.exp 1+1))*Real.exp (-(4*Cp*ell)))) ≤
      (6*F*(2+6*(Real.exp 1+1)))*D^2*ell^6*Real.exp (-(ell/(512*Csp))) := by
  have he := zero_le_one.trans hE
  have hD0 := zero_le_one.trans hD
  have hR : ell/(512*Csp) ≤ 4*Cp*ell := by
    have hx : ell/(512*Csp) ≤ ell := div_le_self he (by linarith only [hsp])
    have hp : (1:ℝ) ≤ 4*Cp := by linarith only [hCp]
    exact hx.trans (by simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hp he)
  have hExp := Real.exp_le_exp.mpr (neg_le_neg hR)
  have hNJ : ((N*(J+1):ℕ):ℝ) ≤ 3*F*D*ell^3 := by
    push_cast
    have h := mul_le_mul hN hJ (by positivity : 0 ≤ (J:ℝ)+1)
      (by positivity : 0 ≤ F*D*ell^2)
    nlinarith only [h]
  have hPow : D*ell^3 ≤ D^2*ell^6 := by
    have h1 := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (n:=3) hE)
    nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ D*ell^3 by positivity)]
  let Q := 2+6*(Real.exp 1+1)
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hA := mul_le_mul_of_nonneg_left hExp (show 0 ≤ 2*Q by positivity)
  calc
    _ = ((N*(J+1):ℕ):ℝ)*((2*Q)*Real.exp (-(4*Cp*ell))) := by unfold Q; ring
    _ ≤ (3*F*D*ell^3)*((2*Q)*Real.exp (-(ell/(512*Csp)))) :=
      mul_le_mul hNJ hA (by positivity) (by positivity)
    _ = (6*F*Q)*(D*ell^3)*Real.exp (-(ell/(512*Csp))) := by ring
    _ ≤ (6*F*Q)*(D^2*ell^6)*Real.exp (-(ell/(512*Csp))) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPow (show 0 ≤ 6*F*Q by positivity)) (Real.exp_nonneg _)
    _ = _ := by unfold Q; ring

end SqrtDiffusion.Algorithm.Digestion
