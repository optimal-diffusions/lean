import SqrtDiffusion.Parameters.DirApproxSchedPrecision

/-! # Item (4): numerical calibrations of the direct residual (startup, grid, estimate, threshold)

For `S : DirApproxSchedData` and `0 < h ≤ h_c`:

* `startup_margins`: the three startup hypotheses `ht`, `hΔ`, `hεstart` of `dirRes_coarse_sound`
  (`D = 16 d₁`, `τ₀ = h/2^J`, `ε = ε_h`, `E_c = S.Ec h`);
* `grid_of_le_Omega`: `hgrid` at `J_val` for every nodal-bound `V_b ≤ Ω_h`;
* `residual_numerics`: `hCL`, `hCest`, `hest` (with `ε_est = K_est E_h`) and `hgrid` at `V = Ω_h`
  (reuse of `retainedCal_residual_validation_numerics`);
* `kappa_res`: the accepted threshold `κ_res = approxResidualKappa C_L (J_val - 1)` is positive.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior Predictor Algorithm.Execution

theorem exp_sub_one_le_three_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x - 1 ≤ 3 * x := by
  have hpos : 0 < Real.exp x := Real.exp_pos _
  have e1 := Real.add_one_le_exp (-x)
  have e2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have e3 := mul_le_mul_of_nonneg_left e1 hpos.le
  have e4 : Real.exp x ≤ 3 := by
    have := Real.exp_le_exp.2 h1
    linarith [Real.exp_one_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left e4 h0]

namespace DirApproxSchedData
variable (S : DirApproxSchedData)

theorem coarseCal : DirectCoarseResidualCalibration S.c S.X.Cstar := S.cal.2.1

theorem hC_le_one : S.hC ≤ 1 := S.sched.retainedCal_hC_le_one

theorem L2_ge_big : 147460 ≤ S.L2 := by
  have h1 := S.L1_pow_eight_le_L2
  have h2 : (104 : ℝ) ^ 8 ≤ S.L1 ^ 8 := pow_le_pow_left₀ (by norm_num) S.L1_ge 8
  have : (147460 : ℝ) ≤ 104 ^ 8 := by norm_num
  linarith

/-- **Startup margins** (`ht`, `hΔ`, `hεstart` of `dirRes_coarse_sound`, `D = 16 d₁`). -/
theorem startup_margins {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) :
    directCoarseStartup S.J h ≤ eulerTiltCommonRadius (1 / 32) / (16 * S.d1) ∧
    (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h ≤
      eulerTiltCommonRadius (1 / 32) / Real.sqrt (16 * S.d1) ∧
    Real.exp (directCoarseStartup S.J h) * S.Ec h +
        coarseStartupMeanConstant * directCoarseStartup S.J h * (16 * S.d1) * Real.sqrt (16 * S.d1) +
      36864 * ((Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h) * (16 * S.d1) ≤ S.eps h := by
  have hd1 := S.d1_pos
  have hd1' := S.sched.common.one_lt_d1
  have hh1 : h ≤ 1 := hhi.trans S.hC_le_one
  have hrad := S.sched.common.directResidual_radius_budget S.coarseCal
  have hstart := S.sched.common.directResidual_startup_budget S.coarseCal
  have hr0 := eulerTiltCommonRadius_pos (by norm_num : (0 : ℝ) < 1 / 32)
  have hr1 := eulerTiltCommonRadius_le_one (1 / 32 : ℝ)
  have h2J : (0 : ℝ) < 2 ^ S.J := by positivity
  have hτ : directCoarseStartup S.J h = h / 2 ^ S.J := rfl
  have hτ0 : 0 ≤ directCoarseStartup S.J h := by rw [hτ]; positivity
  have hT : directCoarseStartup S.J h * (16 * S.d1) ≤ eulerTiltCommonRadius (1 / 32) := by
    have : directCoarseStartup S.J h * (16 * S.d1) ≤ 16 * S.d1 / 2 ^ S.J := by
      rw [hτ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h2J]; nlinarith
    exact this.trans hrad
  have hτ1 : directCoarseStartup S.J h ≤ 1 := by nlinarith
  have hexp := exp_sub_one_le_three_mul hτ0 hτ1
  have hEc0 := S.Ec_nonneg h
  have hEcE := S.Ec_le_E hhi
  have hE := S.sched.retainedCal_E_le h
  have hbig := S.L2_ge_big
  have hε := S.sched.epsilon_pos h
  have hεl := S.sched.retainedCal_inv_sq_le_epsilon hhi
  have hEc : S.Ec h ≤ S.eps h / S.L2 := hEcE.trans hE
  have hEcε : S.Ec h ≤ S.eps h / 147460 := by
    refine hEc.trans ?_
    exact div_le_div_of_nonneg_left hε.le (by norm_num) hbig
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; exact hT
  · have h1 : (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h ≤ 3 * directCoarseStartup S.J h * S.Ec h :=
      mul_le_mul_of_nonneg_right hexp hEc0
    have h2 : 3 * directCoarseStartup S.J h * S.Ec h ≤ 3 * (1 / (16 * S.d1) * eulerTiltCommonRadius (1 / 32)) * S.Ec h := by
      have : directCoarseStartup S.J h ≤ 1 / (16 * S.d1) * eulerTiltCommonRadius (1 / 32) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hT
      exact mul_le_mul_of_nonneg_right (by linarith) hEc0
    have hE1 : S.Ec h ≤ Real.sqrt S.d1 := by
      have : S.E h ≤ Real.sqrt S.d1 := by
        have h3 := S.sched.retainedCal_E_le_sqrt_d2_div_L2 h
        have h4 : Real.sqrt (S.d2 / S.L2) = Real.sqrt S.d1 := by
          congr 1
          show S.sched.common.d2 / S.sched.common.L2 = S.sched.common.d1
          show S.sched.common.L2 * S.sched.common.d1 / S.sched.common.L2 = S.sched.common.d1
          field_simp
        rw [← h4]; exact h3
      exact hEcE.trans this
    have hsq : Real.sqrt (16 * S.d1) = 4 * Real.sqrt S.d1 := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hsd : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt hd1.le
    have hq0 : 0 < Real.sqrt S.d1 := Real.sqrt_pos.2 hd1
    rw [le_div_iff₀ (by positivity)]
    have h3 : (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h * (4 * Real.sqrt S.d1) ≤
        (3 * directCoarseStartup S.J h * Real.sqrt S.d1) * (4 * Real.sqrt S.d1) := by
      apply mul_le_mul _ le_rfl (by positivity) (by positivity)
      calc (Real.exp (directCoarseStartup S.J h) - 1) * S.Ec h ≤ 3 * directCoarseStartup S.J h * S.Ec h :=
            mul_le_mul_of_nonneg_right hexp hEc0
        _ ≤ 3 * directCoarseStartup S.J h * Real.sqrt S.d1 := mul_le_mul_of_nonneg_left hE1 (by positivity)
    have h4 : (3 * directCoarseStartup S.J h * Real.sqrt S.d1) * (4 * Real.sqrt S.d1) =
        12 * (directCoarseStartup S.J h * S.d1) := by
      calc _ = 12 * directCoarseStartup S.J h * (Real.sqrt S.d1 * Real.sqrt S.d1) := by ring
        _ = _ := by rw [hsd]; ring
    have h5 : 0 ≤ directCoarseStartup S.J h * S.d1 := by positivity
    nlinarith
  · -- hεstart
    set τ := directCoarseStartup S.J h with hτdef
    have hsq : Real.sqrt (16 * S.d1) = 4 * Real.sqrt S.d1 := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have t1 : Real.exp τ * S.Ec h ≤ 3 * S.Ec h := by
      have : Real.exp τ ≤ 3 := by
        have := Real.exp_le_exp.2 hτ1
        linarith [Real.exp_one_lt_d9]
      exact mul_le_mul_of_nonneg_right this hEc0
    have t3 : 36864 * ((Real.exp τ - 1) * S.Ec h) * (16 * S.d1) ≤ 110592 * S.Ec h := by
      have h1 : (Real.exp τ - 1) * S.Ec h ≤ 3 * τ * S.Ec h := mul_le_mul_of_nonneg_right hexp hEc0
      have h2 : 36864 * ((Real.exp τ - 1) * S.Ec h) * (16 * S.d1) ≤
          36864 * (3 * τ * S.Ec h) * (16 * S.d1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
      have h3 : 36864 * (3 * τ * S.Ec h) * (16 * S.d1) = 110592 * (τ * (16 * S.d1)) * S.Ec h := by ring
      have h4 : 110592 * (τ * (16 * S.d1)) * S.Ec h ≤ 110592 * 1 * S.Ec h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hT.trans hr1) (by norm_num)) hEc0
      linarith
    have t2 : coarseStartupMeanConstant * τ * (16 * S.d1) * Real.sqrt (16 * S.d1) ≤ S.eps h / 4 := by
      have hsb : 64 * coarseStartupMeanConstant * S.d1 * Real.sqrt S.d1 / 2 ^ S.J ≤ 1 / (4 * S.L2 ^ 2) := hstart
      have e : coarseStartupMeanConstant * τ * (16 * S.d1) * Real.sqrt (16 * S.d1) =
          h * (64 * coarseStartupMeanConstant * S.d1 * Real.sqrt S.d1 / 2 ^ S.J) := by
        rw [hsq, hτdef]; unfold directCoarseStartup; field_simp; ring
      rw [e]
      have hnn : 0 ≤ 64 * coarseStartupMeanConstant * S.d1 * Real.sqrt S.d1 / 2 ^ S.J := by
        have := coarseStartupMeanConstant_pos; positivity
      have h5 : h * (64 * coarseStartupMeanConstant * S.d1 * Real.sqrt S.d1 / 2 ^ S.J) ≤
          1 * (1 / (4 * S.L2 ^ 2)) := mul_le_mul hh1 hsb hnn zero_le_one
      have h6 : 1 / (4 * S.L2 ^ 2) ≤ S.eps h / 4 := by
        have : 1 / S.L2 ^ 2 ≤ S.eps h := hεl
        have e2 : 1 / (4 * S.L2 ^ 2) = (1 / S.L2 ^ 2) / 4 := by field_simp
        rw [e2]; linarith
      linarith
    have : (3 + 110592 / 1) * S.Ec h ≤ 3 / 4 * S.eps h := by
      have : 110595 * S.Ec h ≤ 110595 * (S.eps h / 147460) := mul_le_mul_of_nonneg_left hEcε (by norm_num)
      nlinarith
    linarith

/-- `hgrid` at `J_val` (`eq:val-grid`, first condition) for every nodal bound `V_b ≤ Ω_h`. -/
theorem grid_of_le_Omega {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) {Vb : ℝ} (hV0 : 0 ≤ Vb)
    (hV : Vb ≤ S.sched.retainedCalOmega S.A.COmega h) :
    S.A.Cgrid * (S.J : ℝ) * Real.log (2 + S.A.Cgrid * (S.J : ℝ) * Vb / S.eps h) ≤ S.Jval := by
  have hm := S.sched.retainedCal_validation_node_margin S.A S.retained hh hhi
  have hε := S.sched.epsilon_pos h
  have hCg := S.A.Cgrid_pos
  have hJ : (0 : ℝ) ≤ S.J := Nat.cast_nonneg _
  have hle : 2 + S.A.Cgrid * (S.J : ℝ) * Vb / S.eps h ≤
      2 + S.A.Cgrid * (S.J : ℝ) * S.sched.retainedCalOmega S.A.COmega h / S.eps h := by
    have : S.A.Cgrid * (S.J : ℝ) * Vb ≤ S.A.Cgrid * (S.J : ℝ) * S.sched.retainedCalOmega S.A.COmega h :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    linarith [div_le_div_of_nonneg_right this hε.le]
  have hpos : 0 < 2 + S.A.Cgrid * (S.J : ℝ) * Vb / S.eps h := by
    have : 0 ≤ S.A.Cgrid * (S.J : ℝ) * Vb / S.eps h := by positivity
    linarith
  have hl := Real.log_le_log hpos hle
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hm

/-- **Item (5): the fine margin** `D* ≤ (3/4) c₁/√d₁` (`hDs` of `dirRes_fine_lipschitz`,
`dirRes_fine_residual`), with the fine estimate error `ε = K_est E_h` and `L_f = fineLocalCovConstant · d₁`,
together with `2 h L_f < 1`. -/
theorem fine_margin {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) :
    2 * h * (fineLocalCovConstant S.X.cm S.X.Cm * S.d1) < 1 ∧
    ((Real.exp h - 1) * S.epsN h + 2 * h * (1 + Real.exp h) * S.epsN h) /
        (1 - 2 * h * (fineLocalCovConstant S.X.cm S.X.Cm * S.d1)) ≤
      3 / 4 * (fineLocalRadius S.X.cm S.X.Cm / Real.sqrt S.d1) := by
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hd1 := S.d1_pos
  have hεn0 := S.epsN_nonneg h
  have hcov0 : 0 ≤ fineLocalCovConstant S.X.cm S.X.Cm :=
    fineLocalCovConstant_nonneg S.X.cm_pos S.X.Cm_ge
  have hcov : fineLocalCovConstant S.X.cm S.X.Cm ≤ S.L1 := by
    have h1 := S.cal.2.2.1.2.1
    have hC0 := S.c.one_le_C0
    have h2 : (1 : ℝ) ≤ (S.c.C0 + 1) ^ 4 := one_le_pow₀ (by linarith)
    have h3 : fineLocalCovConstant S.X.cm S.X.Cm ≤ fineLocalCovConstant S.X.cm S.X.Cm * (S.c.C0 + 1) ^ 4 := by
      nlinarith
    have := S.CL1_le_L1
    linarith
  have hhd1 : h * S.d1 ≤ 1 / S.L2 ^ 5 := by
    have h1 := S.sched.retainedCal_hF_mul_d1
    have : h * S.d1 ≤ S.hF * S.d1 := mul_le_mul_of_nonneg_right hf hd1.le
    exact this.trans (le_of_eq h1)
  have hL25 : (5 : ℝ) ≤ S.L2 ^ 4 := by
    have : S.L2 ≤ S.L2 ^ 4 := by
      have := S.L2_ge_one
      nlinarith [pow_le_pow_right₀ this (show 1 ≤ 4 by norm_num)]
    linarith
  have hden : 2 * h * (fineLocalCovConstant S.X.cm S.X.Cm * S.d1) ≤ 1 / 2 := by
    have e : 2 * h * (fineLocalCovConstant S.X.cm S.X.Cm * S.d1) =
        2 * fineLocalCovConstant S.X.cm S.X.Cm * (h * S.d1) := by ring
    rw [e]
    have h1 : 2 * fineLocalCovConstant S.X.cm S.X.Cm * (h * S.d1) ≤ 2 * S.L2 * (1 / S.L2 ^ 5) :=
      mul_le_mul (by nlinarith [S.L1_le_L2]) hhd1 (by positivity) (by positivity)
    have h2 : 2 * S.L2 * (1 / S.L2 ^ 5) = 2 / S.L2 ^ 4 := by field_simp
    have h3 : 2 / S.L2 ^ 4 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  refine ⟨by linarith, ?_⟩
  have hdpos : (0 : ℝ) < 1 - 2 * h * (fineLocalCovConstant S.X.cm S.X.Cm * S.d1) := by linarith
  have hh1 : h ≤ 1 := by
    have h1 := S.sched.retainedCal_hF_mul_d2
    have : S.hF * S.d2 ≤ 1 := by
      rw [h1]; rw [div_le_one (by positivity)]; nlinarith
    have hd2 := S.sched.common.one_lt_d2
    have : S.hF ≤ 1 := by nlinarith [S.sched.hF_pos]
    linarith
  have hexp := exp_sub_one_le_three_mul hh.le hh1
  have he3 : Real.exp h ≤ 3 := by
    have := Real.exp_le_exp.2 hh1
    linarith [Real.exp_one_lt_d9]
  have hnum : (Real.exp h - 1) * S.epsN h + 2 * h * (1 + Real.exp h) * S.epsN h ≤ 11 * h * S.epsN h := by
    have h1 : (Real.exp h - 1) * S.epsN h ≤ 3 * h * S.epsN h := mul_le_mul_of_nonneg_right hexp hεn0
    have h2 : 2 * h * (1 + Real.exp h) * S.epsN h ≤ 8 * h * S.epsN h := by
      have : 2 * h * (1 + Real.exp h) ≤ 8 * h := by nlinarith
      exact mul_le_mul_of_nonneg_right this hεn0
    linarith
  rw [div_le_iff₀ hdpos]
  have hloss := S.sched.retainedCal_loss_fine_hF_E_sqrt_d2 S.A S.retained hf
  have hθ := S.bounds.θ_le_fine
  have hKest : S.A.Kest ≤ S.A.Kl := S.bounds.Kest_le
  have hE0 := S.sched.retainedCal_E_nonneg h
  have hη1 : Real.sqrt S.sched.eta ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := S.sched.retainedCal_eta_le_inv_L2
    have : 1 / S.sched.common.L2 ≤ 1 := by rw [div_le_one hL2]; linarith [S.L2_ge_one]
    nlinarith
  have hsd : Real.sqrt S.d1 ≤ Real.sqrt S.d2 := by
    apply Real.sqrt_le_sqrt
    have := S.sched.retainedCal_n0_add_L1_le_d1
    show S.sched.common.d1 ≤ S.sched.common.L2 * S.sched.common.d1
    nlinarith [S.L2_ge_one]
  have hr := fineLocalRadius_pos S.X.cm_pos S.X.Cm_ge
  have hsd0 : 0 < Real.sqrt S.d1 := Real.sqrt_pos.2 hd1
  have hY : S.hF * S.E h * Real.sqrt S.d2 ≥ 0 := by
    have := S.sched.hF_pos; have := Real.sqrt_nonneg S.d2; positivity
  have hkey : S.A.Kest * (h * S.E h * Real.sqrt S.d1) ≤ S.A.θ := by
    have h1 : h * S.E h * Real.sqrt S.d1 ≤ S.hF * S.E h * Real.sqrt S.d2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hf hE0) hsd hsd0.le (mul_nonneg S.sched.hF_pos.le hE0)
    have h2 : S.A.Kest * (h * S.E h * Real.sqrt S.d1) ≤ S.A.Kl * (S.hF * S.E h * Real.sqrt S.d2) :=
      mul_le_mul hKest h1 (mul_nonneg (mul_nonneg hh.le hE0) hsd0.le) (by linarith [S.A.one_le_Kl])
    have h3 : S.A.Kl * (S.hF * S.E h * Real.sqrt S.d2) ≤ S.A.Kl * S.L1 ^ S.A.ml * (S.hF * S.E h * Real.sqrt S.d2) := by
      have : 1 ≤ S.L1 ^ S.A.ml := one_le_pow₀ S.one_lt_L1.le
      have := mul_le_mul_of_nonneg_left this (by linarith [S.A.one_le_Kl] : 0 ≤ S.A.Kl)
      nlinarith
    have h4 : S.A.θ * (Real.sqrt S.sched.eta / S.L2 ^ 4) ≤ S.A.θ := by
      have : Real.sqrt S.sched.eta / S.L2 ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [S.A.θ_pos]
    have : S.A.Kl * S.L1 ^ S.A.ml * (S.hF * S.E h * Real.sqrt S.d2) ≤ S.A.θ * (Real.sqrt S.sched.eta / S.L2 ^ 4) := hloss
    linarith
  -- assemble
  have e : 3 / 4 * (fineLocalRadius S.X.cm S.X.Cm / Real.sqrt S.d1) *
      (1 - 2 * h * (fineLocalCovConstant S.X.cm S.X.Cm * S.d1)) ≥
      3 / 8 * (fineLocalRadius S.X.cm S.X.Cm / Real.sqrt S.d1) := by
    have : 0 ≤ 3 / 4 * (fineLocalRadius S.X.cm S.X.Cm / Real.sqrt S.d1) := by positivity
    nlinarith
  have h22 : 11 * h * S.epsN h ≤ 3 / 8 * (fineLocalRadius S.X.cm S.X.Cm / Real.sqrt S.d1) := by
    have : 11 * h * S.epsN h * Real.sqrt S.d1 ≤ 3 / 8 * fineLocalRadius S.X.cm S.X.Cm := by
      unfold DirApproxSchedData.epsN
      have : 11 * h * (S.A.Kest * S.E h) * Real.sqrt S.d1 = 11 * (S.A.Kest * (h * S.E h * Real.sqrt S.d1)) := by ring
      rw [this]
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hsd0]
    linarith
  linarith

end DirApproxSchedData

end SqrtDiffusion.Parameters
