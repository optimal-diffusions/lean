import DiffusionLower.Revision20261203.PreprocessingAmbientTinyCalibration

/-! Finite arithmetic for combining the branches of (3.15). The
zero-score convention is explicit, and exponentially tiny parameters
cannot make the two nonconstant terms escape the absolute floor. -/
open MeasureTheory ProbabilityTheory Set Real

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1700000

def remark38Middle (d esc : ℝ) : ℝ := if esc=0 then 0 else sqrt (d/log (d/esc))
def remark38Bulk (d esc u : ℝ) : ℝ := d*esc^2/u
def remark38Rate (d esc u : ℝ) : ℝ := max 1 (max (remark38Middle d esc) (remark38Bulk d esc u))

theorem remark38_exp_budget {d a : ℝ} (_hd : 0≤d) (ha : 0<a) :
    d*exp (-(a*d))≤a⁻¹ := by
  rw [exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos (a*d))).2
  have H := mul_le_mul_of_nonneg_left (add_one_le_exp (a*d)) (inv_nonneg.2 ha.le)
  have hInv : a⁻¹*(a*d)=d := by field_simp [ha.ne']
  linarith only [H,hInv,inv_nonneg.2 ha.le]

theorem remark38_middle_under_tiny_score {d a esc : ℝ} (hd : 1≤d) (ha : 0<a)
    (he : 0≤esc) (hEsc : esc≤exp (-(a*d))) :
    remark38Middle d esc≤sqrt a⁻¹ := by
  unfold remark38Middle
  by_cases h0 : esc=0
  · rw [ite_eq_left h0]
    exact sqrt_nonneg _
  rw [ite_eq_right h0]
  have he0 : 0<esc := lt_of_le_of_ne he (Ne.symm h0)
  have hLog : a*d≤log (d/esc) := by
    rw [log_div (by linarith only [hd] : (0:ℝ)<d).ne' he0.ne']
    have hA := log_le_log he0 hEsc
    rw [log_exp] at hA
    linarith only [hA,log_nonneg hd]
  apply sqrt_le_sqrt
  have hd0 : 0<d := by linarith only [hd]
  exact (div_le_div_of_nonneg_left hd0.le (mul_pos ha hd0) hLog).trans_eq (by field_simp)

theorem remark38_small_score_moderate_tolerance {d a esc u : ℝ} (hd : 1≤d) (ha : 0<a)
    (he : 0≤esc) (hU : exp (-(a*d))≤u)
    (hEsc : esc^2≤exp (-(2*a*d))) :
    remark38Middle d esc≤sqrt a⁻¹ ∧ remark38Bulk d esc u≤a⁻¹ := by
  have hExp : exp (-(a*d))^2=exp (-(2*a*d)) := by
    rw [pow_two,← exp_add]; congr 1; ring
  have hS : esc≤exp (-(a*d)) := (sq_le_sq₀ he (exp_pos _).le).1 (hEsc.trans_eq hExp.symm)
  refine ⟨remark38_middle_under_tiny_score hd ha he hS,?_⟩
  have hd0 : 0≤d := by linarith only [hd]
  unfold remark38Bulk
  calc
    _ ≤ d*exp (-(2*a*d))/exp (-(a*d)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hEsc hd0) (exp_pos _) hU
    _ = d*exp (-(a*d)) := by
      rw [← hExp,pow_two]
      field_simp [exp_ne_zero _]
    _ ≤ _ := remark38_exp_budget hd0 ha

theorem remark38_bulk_under_log_threshold {d a esc u C ℓ : ℝ} (hd : 1≤d) (ha : 0<a)
    (hu : 0<u) (hC : 0≤C) (hL : a*d≤ℓ) (hScore : esc^2≤C*u/ℓ) :
    remark38Bulk d esc u≤C/a := by
  have hd0 : 0<d := by linarith only [hd]
  have hl : 0<ℓ := (mul_pos ha hd0).trans_le hL
  unfold remark38Bulk
  calc
    _ ≤ d*(C*u/ℓ)/u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScore hd0.le) hu.le
    _ = C*d/ℓ := by field_simp [hl.ne',hu.ne']
    _ ≤ C*d/(a*d) := div_le_div_of_nonneg_left (mul_nonneg hC hd0.le) (mul_pos ha hd0) hL
    _ = _ := by field_simp [hd0.ne',ha.ne']

theorem remark38_tiny_tolerance_middle_from_score {d a esc u C : ℝ} (hd : 1≤d)
    (ha : 0<a) (hu : 0<u) (_hC : 0≤C) (he : 0≤esc)
    (hUC : u≤exp (-(a*d))) (hCD : C≤exp (a*d/2))
    (hScore : esc^2≤C*u) :
    remark38Middle d esc≤sqrt (a/4)⁻¹ := by
  have hExp : exp (-((a/4)*d))^2=exp (-(a*d/2)) := by
    rw [pow_two,← exp_add]; congr 1; ring
  have hS : esc^2≤exp (-((a/4)*d))^2 := by
    rw [hExp]
    refine hScore.trans ((mul_le_mul hCD hUC hu.le (exp_nonneg _)).trans_eq ?_)
    rw [← exp_add]
    congr 1
    ring
  exact remark38_middle_under_tiny_score hd (by positivity) he
    ((sq_le_sq₀ he (exp_pos _).le).1 hS)

theorem remark38_max_composition {d esc u q c cMiddle cBulk : ℝ}
    (hc : 0≤c) (hcm : c≤cMiddle) (hcb : c≤cBulk) (h0 : c≤q)
    (hM : cMiddle*remark38Middle d esc≤q) (hB : cBulk*remark38Bulk d esc u≤q)
    (hd : 0≤d) (hu : 0<u) :
    c*remark38Rate d esc u≤q := by
  have hM0 : 0≤remark38Middle d esc := by unfold remark38Middle; split <;> positivity
  have hB0 : 0≤remark38Bulk d esc u := by unfold remark38Bulk; positivity
  unfold remark38Rate
  rw [mul_max_of_nonneg _ _ hc,mul_max_of_nonneg _ _ hc,mul_one]
  exact max_le h0 (max_le ((mul_le_mul_of_nonneg_right hcm hM0).trans hM)
    ((mul_le_mul_of_nonneg_right hcb hB0).trans hB))

end
end DiffusionLower.Revision20261203
