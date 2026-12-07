import SqrtDiffusion.Parameters.DirApproxSchedPrecision
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropMom
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropMixed

/-! # Items (1) and (2): the guards `DirPropMomGuards` and `DirPropMixedGuards` from `eq:schedule`

Constants of the stages (see `docs/implementation/T5-sched-calibration.md`, section 1):
`p = 𝔏₁`, `K = 16 d₁`, `C₀ = 1`, `rate = 1`, `D = 12 𝔡₂`, `B = 3`, `R = √𝔡₂`, `δ₀ = c_cov √a_h L_h/2`,
mixed: `c₀ = 1/32`, `L_cov = 12 L_h`.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Parameters SqrtDiffusion.Posterior SqrtDiffusion.Algorithm.Execution

open DirApproxSchedData in
/-- The stage constants of the second moment tests on an interval of size `h`. -/
def schedPropConsts (S : DirApproxSchedData) (h : ℝ) : DirPropConsts where
  p := S.L1
  K := 16 * S.d1
  C₀ := 1
  rate := 1
  D := 12 * S.d2
  B := 3
  R := Real.sqrt S.d2
  κp := S.X.κp
  κA := S.X.κA
  δ0 := S.X.cCov * Real.sqrt (S.prec h) * S.tol h / 2
  cCov := S.X.cCov

open DirApproxSchedData in
/-- The numbers of the direct coarse step of size `h` (`J = K_Pic = J_cov`, `J_val`, `ρ_J`, `κ_res`). -/
def schedParams (S : DirApproxSchedData) (h : ℝ) : DirApproxParams where
  J := S.J
  Jcov := S.J
  K := S.J
  Nval := S.Jval - 1
  a := S.prec h
  Cstar := S.X.Cstar
  ρ := Predictor.rhoJ S.A.cRho S.J
  L := S.tol h
  κmom := S.X.κ
  ℓmix := 1 / S.L2
  κmix := S.X.κmix
  ε := S.eps h
  κres := approxResidualKappa S.A.CL (S.Jval - 1)

open DirApproxSchedData in
def schedMixedConsts (S : DirApproxSchedData) (h : ℝ) : DirPropMixedConsts where
  p := S.L1
  c0 := 1 / 32
  C0 := 1
  rate := 1
  D := 12 * S.d2
  Lcov := 12 * S.tol h
  ηmix := 1 / (4 * S.L2)


namespace SchedGuards
open DirApproxSchedData

theorem L1_le_d2 (S : DirApproxSchedData) : S.L1 ≤ S.d2 := by
  have h1 := S.sched.retainedCal_n0_add_L1_le_d1
  have h2 := S.sched.retainedCal_one_le_n0
  have h3 : S.d1 ≤ S.d2 := by
    have := S.d1_pos
    have := S.L2_ge_one
    show S.sched.common.d1 ≤ S.sched.common.L2 * S.sched.common.d1
    nlinarith
  have : S.L1 ≤ S.d1 := by
    show S.sched.common.L1 ≤ S.sched.common.d1
    linarith
  exact this.trans h3

/-- `a_h L₁ 𝔡₂ ≤ a_h L₁² 𝔡₂`. -/
theorem aL1d2_le_Y (S : DirApproxSchedData) (h : ℝ) :
    S.prec h * S.L1 * S.d2 ≤ S.prec h * S.L1 ^ 2 * S.d2 := by
  have := S.prec_pos h
  have := S.d2_pos
  have hL := S.one_lt_L1
  have : S.prec h * S.L1 * S.d2 * 1 ≤ S.prec h * S.L1 * S.d2 * S.L1 :=
    mul_le_mul_of_nonneg_left hL.le (by positivity)
  nlinarith

set_option maxHeartbeats 1600000 in
theorem momGuards (S : DirApproxSchedData) {h : ℝ} (hhi : h ≤ S.hC) :
    DirPropMomGuards (schedParams S h) (schedPropConsts S h) := by
  have hL2 := S.L2_pos
  have hap := S.prec_pos h
  have hd := S.d2_pos
  have hd1 := S.d1_pos
  have hL1 := S.one_lt_L1
  have hL104 := S.L1_ge
  have hLL2 := S.L1_le_L2
  have hsq := S.L1_sq_le_L2
  have hY0 : 0 ≤ S.prec h * S.L1 ^ 2 * S.d2 := by positivity
  have hY1 := S.Y_small hhi (K := 1) (le_dirApproxKlMin (by nlinarith [(dirApproxM_ge S.X).1]))
  have hY12 := S.Y_small hhi (K := 12) (le_dirApproxKlMin (by nlinarith [(dirApproxM_ge S.X).1]))
  have h14 := S.thetaMax_le_quarter
  have h164 := S.thetaMax_le_sixtyfourth
  have htol1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
  have haY := aL1d2_le_Y S h
  have hd2eq : S.d2 = S.L2 * S.d1 := rfl
  have hsd : Real.sqrt S.d2 ^ 2 = S.d2 := Real.sq_sqrt hd.le
  have hsd0 : 0 < Real.sqrt S.d2 := Real.sqrt_pos.2 hd
  have hone : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  refine
    { hJ := S.sched.common.J_pos
      ha := hap
      hp := by show (2 : ℝ) ≤ S.L1; linarith
      hrate := by show (0 : ℝ) ≤ 1; norm_num
      hD := by show (1 : ℝ) ≤ 12 * S.d2; linarith
      hK1 := by show (1 : ℝ) ≤ 16 * S.d1; have := S.sched.common.one_lt_d1; linarith
      hKD := by show 16 * S.d1 ≤ 1 * (12 * S.d2); rw [hd2eq]; nlinarith
      hDlower := by
        show 2 * (16 * S.d1) / (1 / 32) ≤ 12 * S.d2
        rw [hd2eq]; nlinarith
      hprec := ?_
      hB := by show (0 : ℝ) ≤ 3; norm_num
      hfloor := ?_
      hR := Real.sqrt_nonneg _
      hlikelihood := ?_
      hcut := ?_
      hκp := S.X.κp_gt
      hκA := S.X.κA_gt
      hsmall := ?_
      hradius := ?_
      hδ0 := ?_
      hRrad := ?_
      hL := htol1
      hCov := S.X.cCov_pos.le
      hκ := S.X.κ_pos
      hθ := ?_
      hE := ?_
      hρ := ?_ }
  · show S.prec h * S.L1 ^ 2 * (12 * S.d2) ≤ dirApproxThr
    have := S.thetaMax_le_thr
    nlinarith
  · show Real.exp (-3 * S.L1) ≤ S.prec h
    have e : -3 * S.L1 = -(3 * S.L1) := by ring
    rw [e]
    exact S.exp_neg_three_L1_le.trans (S.a_lower h)
  · show S.prec h * S.L1 * Real.sqrt S.d2 ^ 2 ≤ 1 / 4
    rw [hsd]; linarith
  · show 8 * (16 * S.d1) / (1 / 32) ≤ Real.sqrt S.d2 ^ 2
    have hL2big : (4096 : ℝ) ≤ S.L2 := by nlinarith
    rw [hsd, hd2eq]; nlinarith [mul_le_mul_of_nonneg_right hL2big hd1.le]
  · show S.prec h * S.L1 * (12 * S.d2) ≤ 1 / 32
    nlinarith
  · -- hradius
    show S.X.κA * Oracle.anchorErrorScale (S.prec h) S.L1 (12 * S.d2) ≤ Real.sqrt S.d2 / 4
    unfold Oracle.anchorErrorScale
    have hκA := S.X.κA_gt
    have hK := S.Y_small hhi (K := 57600 * S.X.κA ^ 2) (le_dirApproxKlMin' (n := 2) (by norm_num) (by
      have hM := (dirApproxM_ge S.X).2.2.1
      have h1 := (dirApproxM_ge S.X).1
      have : S.X.κA ^ 2 ≤ dirApproxM S.X ^ 2 := pow_le_pow_left₀ (by linarith) hM 2
      nlinarith))
    -- u = √(a L1 d2)
    have hu2 : Real.sqrt (S.prec h * S.L1 * S.d2) ^ 2 = S.prec h * S.L1 * S.d2 := Real.sq_sqrt (by positivity)
    have hu0 : 0 ≤ Real.sqrt (S.prec h * S.L1 * S.d2) := Real.sqrt_nonneg _
    have hu : S.X.κA * (240 * Real.sqrt (S.prec h * S.L1 * S.d2)) ≤ 1 / 8 := by
      apply le_of_sq_le_sq _ (by norm_num)
      have : (S.X.κA * (240 * Real.sqrt (S.prec h * S.L1 * S.d2))) ^ 2 =
          57600 * S.X.κA ^ 2 * (S.prec h * S.L1 * S.d2) := by rw [mul_pow, mul_pow, hu2]; ring
      rw [this]
      have : 57600 * S.X.κA ^ 2 * (S.prec h * S.L1 * S.d2) ≤ 57600 * S.X.κA ^ 2 * (S.prec h * S.L1 ^ 2 * S.d2) :=
        mul_le_mul_of_nonneg_left haY (by positivity)
      nlinarith
    have hsplit : Real.sqrt (S.prec h * S.L1) * Real.sqrt S.d2 = Real.sqrt (S.prec h * S.L1 * S.d2) :=
      (Real.sqrt_mul (by positivity) _).symm
    have hdd : S.d2 = Real.sqrt S.d2 * Real.sqrt S.d2 := (Real.mul_self_sqrt hd.le).symm
    calc S.X.κA * (5 * Real.sqrt (S.prec h * S.L1) * (12 * S.d2))
        = (S.X.κA * (60 * (Real.sqrt (S.prec h * S.L1) * Real.sqrt S.d2))) * Real.sqrt S.d2 := by
          conv_lhs => rw [hdd]
          ring
      _ ≤ (1 / 32) * Real.sqrt S.d2 := by
          rw [hsplit]
          apply mul_le_mul_of_nonneg_right _ hsd0.le
          linarith
      _ ≤ Real.sqrt S.d2 / 4 := by linarith
  · -- hδ0
    show Oracle.queryScale (S.prec h) * (S.X.cCov * Real.sqrt (S.prec h) * S.tol h / 2) ≤ Real.sqrt S.d2 / 4
    have ha1 : S.prec h ≤ 1 := S.sched.retainedCal_precision_le_one hhi
    have hq : Oracle.queryScale (S.prec h) ≤ 2 := by
      unfold Oracle.queryScale
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith
    have hq0 := Oracle.queryScale_pos hap
    have hsl := S.sqrtaL_le (h := h)
    have hc : S.X.cCov ≤ 1 := by linarith [S.X.cCov_le, S.X.κ_le]
    have hc0 := S.X.cCov_pos
    have hsa0 : 0 ≤ Real.sqrt (S.prec h) * S.tol h := by have := S.tol_pos h; positivity
    have h1 : S.X.cCov * Real.sqrt (S.prec h) * S.tol h / 2 ≤ Real.sqrt S.d2 / 256 / 2 := by
      have : S.X.cCov * (Real.sqrt (S.prec h) * S.tol h) ≤ 1 * (Real.sqrt S.d2 / 256) :=
        mul_le_mul hc hsl hsa0 (by norm_num)
      linarith
    calc Oracle.queryScale (S.prec h) * (S.X.cCov * Real.sqrt (S.prec h) * S.tol h / 2)
        ≤ 2 * (Real.sqrt S.d2 / 256 / 2) :=
          mul_le_mul hq h1 (by have := S.tol_pos h; positivity) (by norm_num)
      _ ≤ Real.sqrt S.d2 / 4 := by linarith
  · -- hRrad
    show Real.sqrt S.d2 ≤ Real.sqrt (conditioningCoarseRadiusSq (conditioningRadiusCoefficient (1 / 32) 1 1)
      (12 * S.d2) S.L1)
    apply Real.sqrt_le_sqrt
    unfold conditioningCoarseRadiusSq
    have := one_le_dirApproxCoef
    have h2 : S.d2 ≤ 12 * S.d2 + S.L1 := by linarith
    change S.d2 ≤ dirApproxCoef * (12 * S.d2 + S.L1)
    nlinarith
  · -- hθ
    show Tests.covarianceTestTheta (S.prec h) S.L1 (1 / 32) 1 1 (12 * S.d2) 3 ≤ 1 / 8
    unfold Tests.covarianceTestTheta conditioningCoarseComparisonRadius
    have hK := S.Y_small hhi (K := 2156544 * dirApproxCoef) (le_dirApproxKlMin' (n := 2) (by norm_num) (by
      have hM := (dirApproxM_ge S.X).2.2.2.2.1
      have h1 := (dirApproxM_ge S.X).1
      nlinarith))
    have hc1 := one_le_dirApproxCoef
    have hr2 : Real.sqrt (conditioningRadiusCoefficient (1 / 32) 1 1 * (1 + 3) * (12 * S.d2 + S.L1)) ^ 2 =
        dirApproxCoef * 4 * (12 * S.d2 + S.L1) := by
      rw [Real.sq_sqrt (by have : 0 ≤ dirApproxCoef := by linarith
                           positivity)]
      change dirApproxCoef * (1 + 3) * (12 * S.d2 + S.L1) = _
      ring
    have hsqa : Real.sqrt (S.prec h) ^ 2 = S.prec h := Real.sq_sqrt hap.le
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 : 0 ≤ 144 * Real.sqrt 2 * Real.sqrt (S.prec h) * S.L1 *
        Real.sqrt (conditioningRadiusCoefficient (1 / 32) 1 1 * (1 + 3) * (12 * S.d2 + S.L1)) := by positivity
    apply le_of_sq_le_sq _ (by norm_num)
    have e : (144 * Real.sqrt 2 * Real.sqrt (S.prec h) * S.L1 *
        Real.sqrt (conditioningRadiusCoefficient (1 / 32) 1 1 * (1 + 3) * (12 * S.d2 + S.L1))) ^ 2 =
        41472 * (S.prec h * S.L1 ^ 2) * (dirApproxCoef * 4 * (12 * S.d2 + S.L1)) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hr2, hsqa, hs2]; ring
    rw [e]
    have hd2L1 := L1_le_d2 S
    have : 41472 * (S.prec h * S.L1 ^ 2) * (dirApproxCoef * 4 * (12 * S.d2 + S.L1)) ≤
        2156544 * dirApproxCoef * (S.prec h * S.L1 ^ 2 * S.d2) := by
      have h3 : 0 ≤ S.prec h * S.L1 ^ 2 := by positivity
      have h4 : dirApproxCoef * 4 * (12 * S.d2 + S.L1) ≤ dirApproxCoef * 4 * (13 * S.d2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 41472) h3)]
    nlinarith
  · -- hE
    show Tests.covarianceTestAdditiveError S.L1 1 S.X.cCov (S.tol h) ≤ S.X.κ * S.tol h / 4
    unfold Tests.covarianceTestAdditiveError
    have e1 : Real.exp (-1 * S.L1) ≤ S.X.κ / 23 := by
      have : -1 * S.L1 = -S.L1 := by ring
      rw [this]; exact S.exp_neg_L1_le_kappa
    have hs2 : Real.sqrt 2 ≤ 1.42 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hκ := S.X.κ_pos
    have hcC := S.X.cCov_le
    have hcC0 := S.X.cCov_pos
    have ht := S.tol_pos h
    have h1 : 2 * Real.sqrt 2 * Real.exp (-1 * S.L1) ≤ 2 * 1.42 * (S.X.κ / 23) :=
      mul_le_mul (by linarith) e1 (Real.exp_pos _).le (by norm_num)
    have h2 : Real.sqrt 2 * S.X.cCov * S.tol h ≤ 1.42 * (S.X.κ / 12) * S.tol h :=
      mul_le_mul_of_nonneg_right (mul_le_mul hs2 (by linarith) hcC0.le (by norm_num)) ht.le
    have h3 : 2 * 1.42 * (S.X.κ / 23) ≤ S.X.κ / 8 := by linarith
    have h5 := mul_nonneg hκ.le (sub_nonneg.2 htol1)
    linarith
  · -- hρ
    show (Tests.approxMomProbeOffset (S.prec h) S.L1 (1 / 32) (Real.sqrt S.d2) S.X.cCov (S.tol h) S.X.κp +
      Tests.approxMomProbeSlope (S.prec h) S.L1 (1 / 32) S.X.κp * (9 * S.X.κ * S.tol h)) ^ 2 ≤
        S.X.κ * S.tol h / 8
    rw [show 9 * S.X.κ * S.tol h = 9 * (S.X.κ * S.tol h) by ring]
    have haux := dirApprox_rho_aux (a := S.prec h) (p := S.L1) (L := S.tol h) (κp := S.X.κp) (κ := S.X.κ)
      (cC := S.X.cCov) (R := Real.sqrt S.d2) hap.le hL1.le htol1 S.X.κp_gt.le
      (by linarith [S.X.κ_le]) (by linarith [S.X.cCov_le, S.X.κ_le])
    have hκp := S.X.κp_gt
    have hT0 : 0 ≤ Tests.approxMomProbeOffset (S.prec h) S.L1 (1 / 32) (Real.sqrt S.d2) S.X.cCov (S.tol h) S.X.κp +
        Tests.approxMomProbeSlope (S.prec h) S.L1 (1 / 32) S.X.κp * (9 * (S.X.κ * S.tol h)) := by
      have h1 := Tests.approxMomProbeOffset_nonneg (S.prec h) S.L1 (1 / 32) (Real.sqrt S.d2) S.X.cCov
        (S.tol h) S.X.κp (by norm_num) (by linarith) S.X.cCov_pos.le (by linarith)
      have h2 := Tests.approxMomProbeSlope_nonneg (S.prec h) S.L1 (1 / 32) S.X.κp (by norm_num) (by linarith)
      have := S.X.κ_pos
      have : 0 ≤ Tests.approxMomProbeSlope (S.prec h) S.L1 (1 / 32) S.X.κp * (9 * (S.X.κ * S.tol h)) := by
        have := S.tol_pos h
        positivity
      linarith
    have hsq2 := pow_le_pow_left₀ hT0 haux 2
    have hp0 : 0 ≤ S.L1 := by linarith
    have hw2 : (Real.sqrt (S.prec h) * S.tol h) ^ 2 = S.prec h * S.tol h ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hap.le]
    have hsp : Real.sqrt S.L1 ^ 2 = S.L1 := Real.sq_sqrt hp0
    have hb : (10561 * S.X.κp * Real.sqrt S.L1 * (Real.sqrt (S.prec h) * S.tol h)) ^ 2 =
        (10561 * S.X.κp) ^ 2 * S.L1 * (S.prec h * S.tol h ^ 2) := by
      rw [mul_pow, mul_pow, hw2, hsp]
    have hK : 8 * (10561 * S.X.κp) ^ 2 / S.X.κ ≤ S.L1 := S.K_le_L1 (le_dirApproxKlMin' (n := 3) (by norm_num) (by
      have hM := dirApproxM_ge S.X
      have h1 := hM.1
      have hκp' : S.X.κp ≤ dirApproxM S.X := hM.2.1
      have hκi : 1 / S.X.κ ≤ dirApproxM S.X := hM.2.2.2.1
      have hκ := S.X.κ_pos
      have e : 8 * (10561 * S.X.κp) ^ 2 / S.X.κ = 8 * 10561 ^ 2 * S.X.κp ^ 2 * (1 / S.X.κ) := by
        field_simp
      rw [e]
      have h2 : S.X.κp ^ 2 ≤ dirApproxM S.X ^ 2 := pow_le_pow_left₀ (by linarith) hκp' 2
      have h3 : S.X.κp ^ 2 * (1 / S.X.κ) ≤ dirApproxM S.X ^ 2 * dirApproxM S.X :=
        mul_le_mul h2 hκi (by positivity) (by positivity)
      have h4 : (0 : ℝ) ≤ dirApproxM S.X ^ 3 := by positivity
      nlinarith))
    have hκ := S.X.κ_pos
    have haL := S.aL_sq_le (h := h)
    have hL5 : S.L2 ≤ S.L2 ^ 5 := by
      have : 1 ≤ S.L2 := S.L2_ge_one
      nlinarith [pow_le_pow_right₀ this (show 1 ≤ 5 by norm_num)]
    have hc : (10561 * S.X.κp) ^ 2 * S.L1 ≤ S.X.κ * S.L2 ^ 5 / 8 := by
      have e : (10561 * S.X.κp) ^ 2 = (8 * (10561 * S.X.κp) ^ 2 / S.X.κ) * S.X.κ / 8 := by
        field_simp
      rw [e]
      have h1 : (8 * (10561 * S.X.κp) ^ 2 / S.X.κ) * S.X.κ / 8 * S.L1 ≤ S.L1 * S.X.κ / 8 * S.L1 := by
        have := mul_le_mul_of_nonneg_right hK hκ.le
        have := mul_le_mul_of_nonneg_right this hp0
        nlinarith
      have h2 : S.L1 * S.X.κ / 8 * S.L1 ≤ S.X.κ * S.L2 / 8 := by
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ S.X.κ / 8)
        nlinarith
      have h3 : S.X.κ * S.L2 / 8 ≤ S.X.κ * S.L2 ^ 5 / 8 := by nlinarith
      linarith
    have hL2p : 0 < S.L2 ^ 5 := by positivity
    have htl := S.tol_pos h
    calc _ ≤ (10561 * S.X.κp * Real.sqrt S.L1 * (Real.sqrt (S.prec h) * S.tol h)) ^ 2 := hsq2
      _ = (10561 * S.X.κp) ^ 2 * S.L1 * (S.prec h * S.tol h ^ 2) := hb
      _ ≤ (10561 * S.X.κp) ^ 2 * S.L1 * (S.tol h / S.L2 ^ 5) :=
          mul_le_mul_of_nonneg_left haL (by positivity)
      _ ≤ (S.X.κ * S.L2 ^ 5 / 8) * (S.tol h / S.L2 ^ 5) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = S.X.κ * S.tol h / 8 := by field_simp

/-- **Item (2), mixed-time stage** (coarse intervals). -/
theorem mixedGuards (S : DirApproxSchedData) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) :
    DirPropMixedGuards (schedParams S h) (schedMixedConsts S h) h := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hap := S.prec_pos h
  have hd := S.d2_pos
  have htol1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
  have hY12 := S.Y_small hhi (K := 12) (le_dirApproxKlMin (by nlinarith [(dirApproxM_ge S.X).1]))
  have hthr := S.thetaMax_le_thrMixed
  have hone : (1 : ℝ) ≤ S.d2 := (S.sched.common.one_lt_d2).le
  exact
    { hh := hh.le
      hupper := S.three_h_le_log_two hlo hhi
      ha := hap
      hp := by show (2 : ℝ) ≤ S.L1; linarith [S.L1_ge]
      hc0 := by show (0 : ℝ) < 1 / 32; norm_num
      hD := by show (1 : ℝ) ≤ 12 * S.d2; linarith
      hrate := by show (0 : ℝ) ≤ 1; norm_num
      hK0 := by show (1 : ℝ) ≤ 1 * (12 * S.d2); linarith
      hL := by show (1 : ℝ) ≤ 12 * S.tol h; linarith
      hLD := by
        show 12 * S.tol h ≤ 12 * S.d2
        have := S.sched.retainedCal_tolerance_le_d2 h
        linarith
      hprec := by
        show S.prec h * S.L1 ^ 2 * (12 * S.d2) ≤ dirApproxThrMixed
        nlinarith }

end SchedGuards

end SqrtDiffusion.Algorithm.DirectApprox
