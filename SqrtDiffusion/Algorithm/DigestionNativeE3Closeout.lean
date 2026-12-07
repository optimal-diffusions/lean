import SqrtDiffusion.Algorithm.DigestionNativeClippingScalar

/-! The numeric bound on the same good row used in the final Hellinger
ledger, with one decay rate shared by all fixed local errors. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

theorem ProgramConfig.native_E3_final_envelope (c : ProgramConfig)
    {h cap Csp : ℝ} (hh : 0 < h) (hη : 0 < c.eta) (hs : 0 ≤ c.sigma)
    (hss : c.sigma ≤ cap) (he : 0 ≤ c.ell) (hsp : 1 ≤ Csp) :
    90*Real.exp 1*(4*c.Cclip^2*c.sigma*(16:ℝ)^(-(2+c.ell/Csp)))+4*(2:ℝ)^(-c.ell) ≤
      (360*Real.exp 1*c.Cclip^2*cap+4)*Real.exp (-(1/(512*Csp)*c.ell)) := by
  let rate : ℝ := 1/(512*Csp)
  let p := 2+c.ell/Csp
  have hsp0 : 0 < Csp := zero_lt_one.trans_le hsp
  have hrate : rate ≤ Real.log 2 := by
    have ha : rate ≤ 1/2 := by
      unfold rate
      apply (div_le_iff₀ (by positivity)).2
      linarith only [hsp]
    exact ha.trans (by linarith only [Real.log_two_gt_d9])
  have hLp : 0 ≤ c.ell/Csp := div_nonneg he hsp0.le
  have hlog16 : 1 ≤ Real.log 16 := (Real.le_log_iff_exp_le (by norm_num)).2
    (by linarith only [Real.exp_one_lt_three])
  have hp : rate*c.ell ≤ p*Real.log 16 := by
    have hh : rate*c.ell = (1/512)*(c.ell/Csp) := by unfold rate; ring
    rw [hh]
    have hA := mul_le_mul_of_nonneg_right (show (1/512:ℝ) ≤ 1 from by norm_num) hLp
    have hB := mul_le_mul_of_nonneg_left hlog16 (show 0 ≤ p by unfold p; positivity)
    unfold p at *
    nlinarith only [hA,hB]
  have H := c.native_clipping_exponential (p:=p) h hh hη hs hss he hrate hp
  have hRatio := c.radius_ratio hh hη hs
  have hEq : (1/c.eta)*h*((c.localRadius h)^2*(16:ℝ)^(-p)) =
      (4*c.Cclip^2*c.sigma)*(16:ℝ)^(-p) := by
    rw [← hRatio]
    ring
  rw [hEq] at H
  exact H

end SqrtDiffusion.Algorithm.Digestion
