import SqrtDiffusion.Parameters.ScheduleScaleBounds

/-! # Explicit numerical margins for the initial virtual tests

Both original schedules are treated separately. The sufficient absolute range
`L2 ≥ 16` remains explicit; no analytic certificate is a calibration input.
-/
noncomputable section
namespace SqrtDiffusion.Parameters

namespace ExactSchedule
variable {c : Constants} {data : ProblemData}

theorem initial_hC_sq_mul_d1 (p : ExactSchedule c data) :
    p.hC^2*p.common.d1 = 1/p.common.L2^5 := by
  unfold hC
  rw [div_pow, mul_pow, Real.sq_sqrt p.common.d2_pos.le]
  unfold Common.d2
  field_simp [p.common.L2_pos.ne', p.common.d1_pos.ne']

theorem initial_step_sq_mul_d1_le (p : ExactSchedule c data) {h : ℝ}
    (hh : 0 ≤ h) (hhi : h ≤ p.hC) : h^2*p.common.d1 ≤ 1/p.common.L2^5 := by
  calc
    _ ≤ p.hC^2*p.common.d1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hhi 2) p.common.d1_pos.le
    _ = _ := p.initial_hC_sq_mul_d1

theorem initial_step_le_inv_sq (p : ExactSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    h ≤ 1/p.common.L2^2 := by
  have hs : 1 ≤ Real.sqrt p.common.d2 := Real.one_le_sqrt.mpr p.common.one_lt_d2.le
  refine hhi.trans ?_
  unfold hC
  apply one_div_le_one_div_of_le (pow_pos p.common.L2_pos 2)
  nlinarith [pow_pos p.common.L2_pos 2]
end ExactSchedule

namespace ReferenceSchedule
variable {c : Constants} {data : ProblemData}

theorem initial_width_sq_ge_d1 (p : ReferenceSchedule c data) (hL1 : 1 ≤ p.common.L1) :
    p.common.d1 ≤ (p.n0+p.common.L1)^2 := by
  have hs : 1 ≤ Real.sqrt data.dstar := Real.one_le_sqrt.mpr data.one_le_dstar
  have hn : 1 ≤ p.n0 := hs.trans p.sqrt_dstar_le
  have hroot := Real.sq_sqrt (by linarith [data.one_le_dstar] : 0 ≤ data.dstar)
  have hn2 : data.dstar ≤ p.n0^2 := by nlinarith [p.sqrt_dstar_le]
  change data.dstar+p.common.L1 ≤ _
  nlinarith

theorem initial_step_sq_mul_d1_le_fourteen (p : ReferenceSchedule c data) (hL1 : 1 ≤ p.common.L1)
    {h : ℝ} (hh : 0 ≤ h) (hhi : h ≤ p.hC) : h^2*p.common.d1 ≤ 1/p.common.L2^14 := by
  have hn : 0 < p.n0+p.common.L1 := add_pos p.n0_pos p.common.L1_pos
  have hid : p.hC^2*(p.n0+p.common.L1)^2*p.common.L2^14 = 1 := by
    unfold hC
    field_simp [hn.ne', p.common.L2_pos.ne']
  apply (le_div_iff₀ (pow_pos p.common.L2_pos 14)).mpr
  calc
    _ ≤ p.hC^2*p.common.d1*p.common.L2^14 := by
      gcongr
      exact p.common.d1_pos.le
    _ ≤ p.hC^2*(p.n0+p.common.L1)^2*p.common.L2^14 := by
      gcongr
      exact p.initial_width_sq_ge_d1 hL1
    _ = 1 := hid

theorem initial_step_sq_mul_d1_le (p : ReferenceSchedule c data) (hL1 : 1 ≤ p.common.L1)
    {h : ℝ} (hh : 0 ≤ h) (hhi : h ≤ p.hC) : h^2*p.common.d1 ≤ 1/p.common.L2^5 := by
  refine (p.initial_step_sq_mul_d1_le_fourteen hL1 hh hhi).trans ?_
  exact one_div_le_one_div_of_le (pow_pos p.common.L2_pos 5)
    (pow_le_pow_right₀ p.common.one_lt_L2.le (by decide : 5 ≤ 14))

theorem initial_step_le_inv_sq (p : ReferenceSchedule c data) (hL1 : 1 ≤ p.common.L1)
    {h : ℝ} (hhi : h ≤ p.hC) : h ≤ 1/p.common.L2^2 := by
  have hn : 1 ≤ p.n0+p.common.L1 := by linarith [p.n0_pos]
  have hp := pow_le_pow_right₀ p.common.one_lt_L2.le (by decide : 2 ≤ 7)
  refine hhi.trans ?_
  unfold hC
  apply one_div_le_one_div_of_le (pow_pos p.common.L2_pos 2)
  nlinarith [pow_pos p.common.L2_pos 7]
end ReferenceSchedule

theorem initialVirtual_exp_bounds {L2 h : ℝ} (hL : 16 ≤ L2) (hh : 0 ≤ h)
    (hstep : h ≤ 1/L2^2) :
    3*h ≤ Real.log 2 ∧ Real.exp (3*h) ≤ 2 ∧
      0 ≤ Real.exp (3*h)-1 ∧ Real.exp (3*h)-1 ≤ 6*h := by
  have hL0 : 0 < L2 := by linarith
  have h256 : h ≤ 1/256 := hstep.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hl
    exact hl
  have ht : 0 ≤ 3*h := by positivity
  have h3 : 3*h ≤ Real.log 2 := by linarith
  have he : Real.exp (3*h) ≤ 2 := by
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h3
         _ = 2 := Real.exp_log (by norm_num)
  have hc0 : 0 ≤ Real.exp (3*h)-1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have htan := Real.add_one_le_exp (-(3*h))
  have hprod : Real.exp (3*h)*Real.exp (-(3*h)) = 1 := by rw [← Real.exp_add]; simp
  have hm := mul_le_mul_of_nonneg_left htan (Real.exp_pos (3*h)).le
  have hm2 := mul_le_mul_of_nonneg_left he ht
  exact ⟨h3,he,hc0,by nlinarith⟩

/-- A bundle of proved numerical conclusions, never a source input. -/
def InitialVirtualMargins (L2 d1 h tol thetaCov thetaJ thetaMean : ℝ) : Prop :=
    0 < thetaCov*tol ∧ 0 < thetaJ/L2 ∧ 3*h ≤ Real.log 2 ∧ Real.exp (3*h) ≤ 2 ∧
    0 ≤ Real.exp (3*h)-1 ∧ Real.exp (3*h)-1 ≤ 6*h ∧
    480*(Real.exp (3*h)-1)^2*(thetaCov*tol)^2 ≤ 1 ∧
    (Real.exp (3*h)-1)^2/2*(512*d1+(thetaCov*tol)^2) ≤ 1 ∧
    8*(thetaCov*tol)*(thetaJ/L2) ≤ thetaMean*tol ∧
    Real.exp ((Real.exp (3*h)-1)^2/2*(512*d1+(thetaCov*tol)^2)) ≤ Real.exp 1

/-- This is elementary scalar algebra. The two source wrappers below derive
every step/scale input from their own literal schedules. -/
theorem initialVirtual_scalar_margins {L2 d1 h tol thetaCov thetaJ thetaMean : ℝ}
    (hL : 16 ≤ L2) (hd : 0 ≤ d1) (hh : 0 ≤ h) (htol : 0 < tol)
    (hstep : h ≤ 1/L2^2) (hsq : h^2*d1 ≤ 1/L2^5) (hprod : h*tol ≤ 1/L2^4)
    (hCov : 0 < thetaCov) (hCov1 : thetaCov ≤ 1)
    (hJ : 0 < thetaJ) (hJM : thetaJ ≤ thetaMean) :
    InitialVirtualMargins L2 d1 h tol thetaCov thetaJ thetaMean := by
  have hL0 : 0 < L2 := by linarith
  obtain ⟨h3,he,hc0,hc⟩ := initialVirtual_exp_bounds hL hh hstep
  have hell : 0 < thetaCov*tol := mul_pos hCov htol
  have hpair : (Real.exp (3*h)-1)*(thetaCov*tol) ≤ 6*thetaCov/L2^4 := by
    calc
      _ ≤ (6*h)*(thetaCov*tol) := mul_le_mul_of_nonneg_right hc hell.le
      _ = 6*thetaCov*(h*tol) := by ring
      _ ≤ 6*thetaCov*(1/L2^4) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  have hpair2 : (Real.exp (3*h)-1)^2*(thetaCov*tol)^2 ≤ 36*thetaCov^2/L2^8 := by
    have hs := pow_le_pow_left₀ (mul_nonneg hc0 hell.le) hpair 2
    convert hs using 1 <;> norm_num [mul_pow, div_pow, ← pow_mul]
  have htheta2 : thetaCov^2 ≤ 1 := by nlinarith
  have hL5 : (16 : ℝ)^5 ≤ L2^5 := pow_le_pow_left₀ (by norm_num) hL 5
  have hL8 : (16 : ℝ)^8 ≤ L2^8 := pow_le_pow_left₀ (by norm_num) hL 8
  have hsmall8 : 17280*thetaCov^2/L2^8 ≤ 1 := by
    apply (div_le_iff₀ (pow_pos hL0 8)).mpr
    nlinarith
  have habs : 480*(Real.exp (3*h)-1)^2*(thetaCov*tol)^2 ≤ 1 := by
    calc
      _ ≤ 480*(36*thetaCov^2/L2^8) := by nlinarith [hpair2]
      _ = 17280*thetaCov^2/L2^8 := by ring
      _ ≤ 1 := hsmall8
  have hc2 : (Real.exp (3*h)-1)^2 ≤ 36*h^2 := by nlinarith
  have hcd : (Real.exp (3*h)-1)^2*d1 ≤ 36/L2^5 := by
    calc
      _ ≤ 36*(h^2*d1) := by nlinarith [mul_le_mul_of_nonneg_right hc2 hd]
      _ ≤ 36*(1/L2^5) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = _ := by ring
  have hbudget : (Real.exp (3*h)-1)^2/2*(512*d1+(thetaCov*tol)^2) ≤
      9216/L2^5+18*thetaCov^2/L2^8 := by
    calc
      _ = 256*((Real.exp (3*h)-1)^2*d1) +
          (1/2 : ℝ)*((Real.exp (3*h)-1)^2*(thetaCov*tol)^2) := by ring
      _ ≤ 256*(36/L2^5)+(1/2 : ℝ)*(36*thetaCov^2/L2^8) :=
        add_le_add (mul_le_mul_of_nonneg_left hcd (by norm_num))
          (mul_le_mul_of_nonneg_left hpair2 (by norm_num))
      _ = _ := by ring
  have hterm5 : 9216/L2^5 ≤ 9216/(16 : ℝ)^5 := by gcongr
  have hterm8 : 18*thetaCov^2/L2^8 ≤ 18/(16 : ℝ)^8 := by
    calc
      _ ≤ 18/L2^8 := div_le_div_of_nonneg_right (by nlinarith) (pow_nonneg hL0.le 8)
      _ ≤ _ := by gcongr
  have hbudget1 : (Real.exp (3*h)-1)^2/2*(512*d1+(thetaCov*tol)^2) ≤ 1 := by
    have hnum : 9216/(16 : ℝ)^5+18/(16 : ℝ)^8 ≤ 1 := by norm_num
    linarith
  have hmean : 8*(thetaCov*tol)*(thetaJ/L2) ≤ thetaMean*tol := by
    have hm0 : 0 < thetaMean := hJ.trans_le hJM
    have hm : 8*thetaCov*thetaJ ≤ L2*thetaMean := by
      have hCJ : thetaCov*thetaJ ≤ thetaMean :=
        (mul_le_mul_of_nonneg_right hCov1 hJ.le).trans (by simpa using hJM)
      nlinarith
    calc
      _ = tol*((8*thetaCov*thetaJ)/L2) := by ring
      _ ≤ tol*thetaMean := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hL0).mpr (by simpa only [mul_comm] using hm)) htol.le
      _ = _ := by ring
  exact ⟨hell,div_pos hJ hL0,h3,he,hc0,hc,habs,hbudget1,hmean,Real.exp_le_exp.mpr hbudget1⟩

theorem initialVirtual_densityBudget_algebra (h d1 ell : ℝ) :
    (Real.exp (3*h)-1)^2/2*(32*(16*d1)+9*(ell/3)^2) =
      (Real.exp (3*h)-1)^2/2*(512*d1+ell^2) := by ring

namespace ExactSchedule
variable {c : Constants} {data : ProblemData}

theorem initialVirtual_margins (p : ExactSchedule c data) {h thetaCov thetaJ thetaMean : ℝ}
    (hh : 0 < h) (hhi : h ≤ p.hC) (_hL1 : 1 ≤ p.common.L1) (hL2 : 16 ≤ p.common.L2)
    (hCov : 0 < thetaCov) (hCov1 : thetaCov ≤ 1) (hJ : 0 < thetaJ) (hJM : thetaJ ≤ thetaMean) :
    InitialVirtualMargins p.common.L2 p.common.d1 h (p.tolerance h) thetaCov thetaJ thetaMean :=
  initialVirtual_scalar_margins hL2 p.common.d1_pos.le hh.le (p.tolerance_pos h)
    (p.initial_step_le_inv_sq hhi) (p.initial_step_sq_mul_d1_le hh.le hhi)
    (p.step_mul_tolerance_le hh) hCov hCov1 hJ hJM
end ExactSchedule

namespace ReferenceSchedule
variable {c : Constants} {data : ProblemData}

theorem initialVirtual_margins (p : ReferenceSchedule c data) {h thetaCov thetaJ thetaMean : ℝ}
    (hh : 0 < h) (hhi : h ≤ p.hC) (hL1 : 1 ≤ p.common.L1) (hL2 : 16 ≤ p.common.L2)
    (hCov : 0 < thetaCov) (hCov1 : thetaCov ≤ 1) (hJ : 0 < thetaJ) (hJM : thetaJ ≤ thetaMean) :
    InitialVirtualMargins p.common.L2 p.common.d1 h (p.tolerance h) thetaCov thetaJ thetaMean :=
  initialVirtual_scalar_margins hL2 p.common.d1_pos.le hh.le (p.tolerance_pos h)
    (p.initial_step_le_inv_sq hL1 hhi) (p.initial_step_sq_mul_d1_le hL1 hh.le hhi)
    (p.step_mul_tolerance_le hh) hCov hCov1 hJ hJM
end ReferenceSchedule

end SqrtDiffusion.Parameters
