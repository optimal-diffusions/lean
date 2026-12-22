import DiffusionLower.Revision20261203.PreprocessingRemark38TinyRates

/-! Tiny tolerances in (3.15): calibrating the actual common-pair
thresholds shows that the two additional rate terms are bounded here.
The surviving lower bound is the separate fresh-query floor. -/
open Real Set
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2100000

theorem remark38_tiny_observation_budget {N d a c u C : ℝ} (hN : 0≤N) (hC : 0≤C)
    (hNd : N≤exp (c*d)) (hUd : u≤exp (-(a*d))) (hMargin : 2*C≤exp ((a-c)*d)) :
    N*(C*u)≤1/2 := by
  have H : N*u≤exp (c*d)*exp (-(a*d)) :=
    (mul_le_mul_of_nonneg_left hUd hN).trans (mul_le_mul_of_nonneg_right hNd (exp_nonneg _))
  rw [← exp_add,show c*d+ -(a*d)= -((a-c)*d) by ring,exp_neg] at H
  have He : C*(exp ((a-c)*d))⁻¹≤1/2 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).2
    linarith only [hMargin]
  exact (show N*(C*u)=C*(N*u) by ring).le.trans ((mul_le_mul_of_nonneg_left H hC).trans He)

theorem remark38_tiny_H_terms {d a δ esc ε : ℝ} (hd : 1≤d)
    (ha : 0<a) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) (he : 0≤esc)
    (hExp : ε^2≤exp (-(a*d))) (hBig : 2≤a*d) (hC : 81920≤exp (a*d/2))
    (hNec : esc^2≤81920*ε^2/log (d/(δ*ε))) :
    remark38Middle d esc≤sqrt (a/4)⁻¹ ∧ remark38Bulk d esc (ε^2)≤163840/a := by
  have hLog : a*d/2≤log (d/(δ*ε)) := by
    have H := log_le_log (sq_pos_of_pos hε) hExp
    rw [log_exp,log_pow] at H
    norm_num at H
    rw [log_div (by linarith only [hd] : (0:ℝ)<d).ne' (by positivity),
      log_mul hδ.ne' hε.ne']
    linarith only [H,log_nonneg hd,(log_nonpos_iff hδ.le).2 hδ1]
  have hL1 : 1≤log (d/(δ*ε)) := by linarith only [hBig,hLog]
  have hS : esc^2≤81920*ε^2 := hNec.trans (div_le_self (by positivity) hL1)
  refine ⟨remark38_tiny_tolerance_middle_from_score hd ha (sq_pos_of_pos hε) (by norm_num) he
    hExp hC hS,?_⟩
  exact (remark38_bulk_under_log_threshold hd (show 0<a/2 by positivity) (sq_pos_of_pos hε)
    (by norm_num) (show (a/2)*d≤log (d/(δ*ε)) by linarith only [hLog]) hNec).trans_eq (by ring)

theorem remark38_tiny_TV_terms {d a δ esc τ : ℝ} (hd : 1≤d)
    (ha : 0<a) (hδ : 0<δ) (hδ1 : δ≤1) (hτ : 0<τ) (he : 0≤esc)
    (hExp : τ≤exp (-(a*d))) (hC : 11520/exp (-64)≤exp (a*d/2))
    (hNec : esc^2≤(11520/exp (-64))*τ^2/log (exp 1*d/δ)) :
    remark38Middle d esc≤sqrt (a/4)⁻¹ ∧
      remark38Bulk d esc τ≤(11520/exp (-64))/a := by
  let C := (11520:ℝ)/exp (-64)
  have hC0 : 0≤C := by unfold C; positivity
  have hL : 1≤log (exp 1*d/δ) := by
    rw [log_div (by positivity : exp 1*d≠0) hδ.ne',
      log_mul (exp_ne_zero _) (by linarith only [hd] : 0<d).ne',log_exp]
    linarith only [log_nonneg hd,(log_nonpos_iff hδ.le).2 hδ1]
  have hS : esc^2≤C*τ^2 := hNec.trans (div_le_self (by positivity) hL)
  have hb : τ≤1 := hExp.trans (exp_le_one_iff.2 (by
    have H := mul_nonneg ha.le (by linarith only [hd] : 0≤d)
    linarith only [H]))
  have H : τ^2≤τ := by nlinarith only [mul_le_mul_of_nonneg_right hb hτ.le]
  refine ⟨remark38_tiny_tolerance_middle_from_score hd ha hτ hC0 he hExp hC
    (hS.trans (mul_le_mul_of_nonneg_left H hC0)),?_⟩
  have H0 := mul_le_mul_of_nonneg_left hExp (by linarith only [hd] : 0≤d)
  have HB := remark38_exp_budget (by linarith only [hd] : 0≤d) ha
  unfold remark38Bulk
  calc
    _ ≤ d*(C*τ^2)/τ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS (by linarith only [hd])) hτ.le
    _ = C*(d*τ) := by field_simp [hτ.ne']
    _ ≤ C*a⁻¹ := mul_le_mul_of_nonneg_left (H0.trans HB) hC0
    _ = _ := by ring

end
end DiffusionLower.Revision20261203
