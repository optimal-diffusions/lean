import SqrtDiffusion.CurrentMatching.Constants.AnalyticConstants

/-! Literal scalar estimates used in the printed mesh and Picard count. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.Algorithm.Digestion

theorem eta_log_square {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    η*(Real.log (Real.exp 1/η))^2≤4/Real.exp 1 := by
  let t := Real.log (Real.exp 1/η)
  have ht : t=1-Real.log η := by dsimp [t]; rw [Real.log_div (Real.exp_pos _).ne' hη.ne',Real.log_exp]
  have ht1 : 1≤t := by rw [ht]; linarith only [Real.log_nonpos hη.le hη1]
  have H : t/2≤Real.exp (t/2-1) := by linarith only [Real.add_one_le_exp (t/2-1)]
  have H' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [ht1] : 0≤t/2) H 2)
    (show 0≤4*η by positivity)
  have heq : 4*η*(Real.exp (t/2-1))^2=4/Real.exp 1 := by
    have heExp : (Real.exp (t/2-1))^2=Real.exp (t-2) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    calc
      _ = 4*(Real.exp (Real.log η)*Real.exp (t-2)) := by
        rw [Real.exp_log hη,heExp]
        ring
      _ = 4*Real.exp (-1) := by rw [← Real.exp_add]; congr 2; linarith only [ht]
      _ = _ := by rw [Real.exp_neg]; ring
  rw [heq] at H'
  change η*t^2≤_
  nlinarith only [H']

theorem eta_rounded_rows {Cr Cm η : ℝ} (hr : 0≤Cr) (hm : 2≤Cm)
    (hη : 0<η) (hη1 : η≤1) :
    η*(Nat.ceil (Cm*(Nat.ceil (Cr*Real.log (Real.exp 1/η)):ℝ)^2):ℝ)≤2*Cm*(Cr+1)^2 := by
  let t := Real.log (Real.exp 1/η)
  let r := Nat.ceil (Cr*t)
  let k := Nat.ceil (Cm*(r:ℝ)^2)
  let A := Cm*(Cr+1)^2
  have hm0 : 0≤Cm := by linarith only [hm]
  have ht1 : 1≤t := by
    dsimp [t]
    rw [Real.log_div (Real.exp_pos _).ne' hη.ne',Real.log_exp]
    linarith only [Real.log_nonpos hη.le hη1]
  have hrUpper : (r:ℝ)≤(Cr+1)*t := by
    have H := (Nat.ceil_lt_add_one (mul_nonneg hr (by linarith only [ht1] : 0≤t))).le
    change (r:ℝ)≤Cr*t+1 at H
    nlinarith only [H,ht1]
  have hk : (k:ℝ)≤A*t^2+1 := by
    have H := (Nat.ceil_lt_add_one (show 0≤Cm*(r:ℝ)^2 by positivity)).le
    have H' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg r) hrUpper 2) hm0
    dsimp only [A]
    nlinarith only [H,H']
  have hA : 2≤A := by
    have H : 1≤(Cr+1)^2 := one_le_pow₀ (by linarith only [hr])
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_left H hm0,hm]
  have he : (8/3:ℝ)≤Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hfrac : 4/Real.exp 1≤3/2 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [he])
  have hLog := (eta_log_square hη hη1).trans hfrac
  change η*t^2≤3/2 at hLog
  have H := mul_le_mul_of_nonneg_left hk hη.le
  have H' := mul_le_mul_of_nonneg_left hLog (by linarith only [hA] : 0≤A)
  change η*(k:ℝ)≤2*Cm*(Cr+1)^2
  dsimp only [A] at H H' hA
  nlinarith only [H,H',hη1,hA]

theorem picard_ceil_ge_log_sqrt {D ell C : ℝ} (hD : 1≤D) (he : 1≤ell)
    (hC : 0<C) (hlogD : Real.log D≤ell) (hlogC : Real.log C≤ell) :
    Real.logb 2 (C*Real.sqrt D)≤(Nat.ceil (16*ell):ℝ) := by
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1/2:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have H : Real.logb 2 (C*Real.sqrt D)≤3*ell := by
    unfold Real.logb
    apply (div_le_iff₀ h2).mpr
    rw [Real.log_mul hC.ne' (Real.sqrt_pos.mpr (zero_lt_one.trans_le hD)).ne',
      Real.log_sqrt (zero_le_one.trans hD)]
    nlinarith only [mul_le_mul_of_nonneg_right hhalf (zero_le_one.trans he),hlogD,hlogC]
  exact H.trans ((by linarith only [he] : 3*ell≤16*ell).trans (Nat.le_ceil _))

end SqrtDiffusion.CurrentMatching.Constants
