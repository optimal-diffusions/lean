import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndLastInd
import SqrtDiffusion.Parameters.DirApproxV3BndScales
import SqrtDiffusion.Parameters.DirApproxSchedScales

/-! # `lem:last-coarse-acceptance` under `eq:schedule`: the numerical margins

For `S : DirApproxSchedData` with the nominal moment constants `(c_m, C_m) = (1/32, 16)` of the starting event
(an admissible choice of the free absolute constants `DirApproxConsts`, fixed first) and a coarse interval
`h_f ≤ h ≤ 2 h_f`, `h ≤ h_c` (the last coarse scale), this file discharges the numerical hypotheses of
`rhoGood_of_local` and concludes `lastCoarse_rhoGood`: the record-free certificate hypotheses `RhoGood` of the exact-score
comparison at `ρ_J` hold for every row `m ≤ J` from

* the starting moment event `PosteriorExpMoment prior s z (1/32) (16 d₁)`, and
* the own-centered exponential moments (`(1/32, 16 d₁)`) at the Euler look-ahead point and at the auxiliary points
  (explicit hypotheses `hmE`, `hmA`, the interface to `lem:forward-posterior-moments`).

Margins proved (explicit constants): `L_h ≥ d₂/2`; `h d₁ ≤ 2/𝔏₂⁵`; the auxiliary displacement
`δ = coarseTrajectoryDelta` satisfies `δ √d₁ ≤ 2/𝔏₂³ ≤ c₁`; the common-center second moment `D d₁ + (…)² ≤ 3 L_h`
(`O(d₁) ≪ L_h`); the Euler look-ahead Jeffreys margin.
-/
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.RhoJ
  SqrtDiffusion.Parameters

namespace LastCoarse
variable (S : DirApproxSchedData)

/-- On the last coarse scale: `L_h ≥ d₂/2`. -/
theorem tol_ge_half_d2 {h : ℝ} (hlo : S.hF ≤ h) (h2 : h ≤ 2 * S.hF) : S.d2 / 2 ≤ S.tol h := by
  have hF := S.sched.hF_pos
  have hh : 0 < h := hF.trans_le hlo
  have e := S.sched.step_mul_tolerance_eq hh hlo
  have e2 := S.sched.retainedCal_hF_mul_d2
  have ht := S.tol_pos h
  have hL4 : 0 < S.L2 ^ 4 := pow_pos S.L2_pos 4
  -- h · tol = hF · d2
  have e3 : h * S.tol h = S.hF * S.d2 := by rw [e]; exact e2.symm
  have hd2 := S.d2_pos
  have : S.hF * S.d2 ≤ 2 * S.hF * S.tol h := by
    rw [← e3]; nlinarith [mul_le_mul_of_nonneg_right h2 ht.le]
  nlinarith

/-- `h d₁ ≤ 2/𝔏₂⁵` on the last coarse scale. -/
theorem h_d1_le_two {h : ℝ} (h2 : h ≤ 2 * S.hF) : h * S.d1 ≤ 2 / S.L2 ^ 5 := by
  have e := S.sched.retainedCal_hF_mul_d1
  have hd := S.d1_pos
  have := mul_le_mul_of_nonneg_right h2 hd.le
  calc h * S.d1 ≤ 2 * S.hF * S.d1 := this
    _ = 2 * (S.hF * S.d1) := by ring
    _ = 2 / S.L2 ^ 5 := by rw [e]; ring

theorem two_le_L2_mul_radius (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) :
    2 ≤ S.L2 * fineLocalRadius (1 / 32) 16 := by
  have key := S.two_le_CL1_mul_radius
  rw [hcm, hCm] at key
  have hr : 0 < fineLocalRadius (1 / 32) 16 := fineLocalRadius_pos (by norm_num) (by norm_num)
  have h1 := S.CL1_le_L1
  have h2 := S.L1_le_L2
  nlinarith

theorem L2_pow_ge (n : ℕ) (hn : 1 ≤ n) : S.L2 ≤ S.L2 ^ n := by
  have hbig := S.L2_ge_big
  exact le_self_pow₀ (by linarith) (by omega)

/-- `δ √d₁ ≤ 2/𝔏₂³` for the displacement budget `δ = coarseTrajectoryDelta` of the auxiliary points. -/
theorem delta_sqrt_d1_le {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF) :
    coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * Real.sqrt S.d1 ≤ 2 / S.L2 ^ 3 := by
  have p := S.scale hlo hhi
  have hd := S.d1_pos
  have hL2 := S.L2_pos
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hs : 0 < Real.sqrt S.d1 := Real.sqrt_pos.2 hd
  have hss : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt hd.le
  have hCs : 0 ≤ S.X.Cstar := by linarith [S.X.Cstar_ge]
  have hA := coarseTrajectoryA_pos
  -- √(L/b) ≤ √d1
  have hLb : Real.sqrt (S.tol h / S.L2) ≤ Real.sqrt S.d1 := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hL2]
    have := p.tolerance_upper
    linarith
  -- A C* J^3 ≤ b and J ≤ b
  have hK : coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 3 ≤ S.L2 := by
    have h1 : coarseTrajectoryA * S.X.Cstar ≤ 3 * Real.sqrt 3 * coarseTrajectoryA * S.X.Cstar := by
      have h3 : (1 : ℝ) ≤ 3 * Real.sqrt 3 := by
        have : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have h4 : 0 ≤ coarseTrajectoryA * S.X.Cstar := by positivity
      nlinarith
    have hb := p.component_budget (coarseTrajectoryB_terms hCs).2.1
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg _) 3)).trans hb
  have hJb := p.J_le_b
  have hJ0 : (0 : ℝ) ≤ S.J := Nat.cast_nonneg _
  have h4 : coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 ≤ S.L2 ^ 2 := by
    calc coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4
        = (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 3) * S.J := by ring
      _ ≤ S.L2 * S.L2 := mul_le_mul hK hJb hJ0 hL2.le
      _ = S.L2 ^ 2 := by ring
  have hhd := h_d1_le_two S h2
  unfold coarseTrajectoryDelta
  have e : coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h * Real.sqrt (S.tol h / S.L2) * Real.sqrt S.d1 ≤
      coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * (h * S.d1) := by
    have : Real.sqrt (S.tol h / S.L2) * Real.sqrt S.d1 ≤ S.d1 := by
      nlinarith [Real.sqrt_nonneg (S.tol h / S.L2)]
    have hq : 0 ≤ coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h := by positivity
    calc coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h * Real.sqrt (S.tol h / S.L2) * Real.sqrt S.d1
        = (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h) *
          (Real.sqrt (S.tol h / S.L2) * Real.sqrt S.d1) := by ring
      _ ≤ (coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * h) * S.d1 :=
          mul_le_mul_of_nonneg_left this hq
      _ = _ := by ring
  refine e.trans ?_
  calc coarseTrajectoryA * S.X.Cstar * (S.J : ℝ) ^ 4 * (h * S.d1)
      ≤ S.L2 ^ 2 * (2 / S.L2 ^ 5) := mul_le_mul h4 hhd (by positivity) (by positivity)
    _ = 2 / S.L2 ^ 3 := by field_simp

theorem hd1_one : 1 ≤ S.d1 := S.sched.common.one_lt_d1.le

theorem h_pos {h : ℝ} (hlo : S.hF ≤ h) : 0 < h := S.sched.hF_pos.trans_le hlo

/-- `3h ≤ c₁/d₁`. -/
theorem tau_margin (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h)
    (h2 : h ≤ 2 * S.hF) : 3 * h ≤ fineLocalRadius (1 / 32) 16 / S.d1 := by
  have hd := S.d1_pos
  have hh := h_pos S hlo
  have hhd := h_d1_le_two S h2
  have hr := two_le_L2_mul_radius S hcm hCm
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  rw [le_div_iff₀ hd]
  have h5 : 3 * (2 / S.L2 ^ 5) ≤ fineLocalRadius (1 / 32) 16 := by
    have : (3 : ℝ) ≤ S.L2 ^ 4 := by
      have : (147460 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) hbig 4
      nlinarith [(by norm_num : (3 : ℝ) ≤ 147460 ^ 4)]
    have e : 3 * (2 / S.L2 ^ 5) = 6 / S.L2 ^ 5 := by ring
    rw [e, div_le_iff₀ (by positivity)]
    have hrp : 0 < fineLocalRadius (1 / 32) 16 := fineLocalRadius_pos (by norm_num) (by norm_num)
    have h6 : 6 * S.L2 ≤ S.L2 ^ 5 := by
      have : (6 : ℝ) ≤ S.L2 ^ 4 := by
        have : (147460 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) hbig 4
        nlinarith [(by norm_num : (6 : ℝ) ≤ 147460 ^ 4)]
      calc 6 * S.L2 ≤ S.L2 ^ 4 * S.L2 := by nlinarith
        _ = S.L2 ^ 5 := by ring
    nlinarith
  nlinarith

/-- `δ ≤ c₁/√d₁`. -/
theorem delta_margin (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF) :
    coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar ≤ fineLocalRadius (1 / 32) 16 / Real.sqrt S.d1 := by
  have hd := S.d1_pos
  have hs : 0 < Real.sqrt S.d1 := Real.sqrt_pos.2 hd
  rw [le_div_iff₀ hs]
  have h1 := delta_sqrt_d1_le S hlo hhi h2
  have hr := two_le_L2_mul_radius S hcm hCm
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hrp : 0 < fineLocalRadius (1 / 32) 16 := fineLocalRadius_pos (by norm_num) (by norm_num)
  have h3 : 2 / S.L2 ^ 3 ≤ fineLocalRadius (1 / 32) 16 := by
    rw [div_le_iff₀ (by positivity)]
    have : S.L2 ≤ S.L2 ^ 3 := L2_pow_ge S 3 (by norm_num)
    nlinarith
  linarith

/-- The common-center second moment margin `D d₁ + (…)² ≤ 3 L_h`. -/
theorem num_margin (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) (h2 : h ≤ 2 * S.hF) :
    fineLocalCovConstant (1 / 32) 16 * S.d1 +
      (fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
        fineLocalMeanSpaceConstant (1 / 32) 16 *
          coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar * S.d1) ^ 2 ≤ 3 * S.tol h := by
  have hd := S.d1_pos
  have hs : 0 < Real.sqrt S.d1 := Real.sqrt_pos.2 hd
  have hss : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt hd.le
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hL12 := S.L1_le_L2
  have hA : fineLocalMeanTimeConstant (1 / 32) 16 ≤ S.L1 := by
    have := S.locA_le; rwa [hcm, hCm] at this
  have hB : fineLocalMeanSpaceConstant (1 / 32) 16 ≤ S.L1 := by
    have := S.locB_le; rwa [hcm, hCm] at this
  have hD : fineLocalCovConstant (1 / 32) 16 ≤ S.L1 := by
    have := S.locD_le; rwa [hcm, hCm] at this
  have hA0 : 0 ≤ fineLocalMeanTimeConstant (1 / 32) 16 :=
    (fineLocalMeanTimeConstant_pos (by norm_num) (by norm_num)).le
  have hB0 : 0 ≤ fineLocalMeanSpaceConstant (1 / 32) 16 :=
    fineLocalMeanSpaceConstant_nonneg (by norm_num) (by norm_num)
  have hhd := h_d1_le_two S h2
  have hh := h_pos S hlo
  have hδ := delta_sqrt_d1_le S hlo hhi h2
  have hδ0 : 0 ≤ coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar := (S.scale hlo hhi).delta_nonneg
  set δ := coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar with hδdef
  have hL5 : (6 : ℝ) ≤ S.L2 ^ 2 := by
    have : (147460 : ℝ) ^ 2 ≤ S.L2 ^ 2 := pow_le_pow_left₀ (by norm_num) hbig 2
    nlinarith [(by norm_num : (6 : ℝ) ≤ 147460 ^ 2)]
  -- off ≤ √d1
  have hoff1 : fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) ≤
      (1 / 4) * Real.sqrt S.d1 := by
    have e : fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) =
        3 * fineLocalMeanTimeConstant (1 / 32) 16 * (h * S.d1) * Real.sqrt S.d1 := by ring
    rw [e]
    have h1 : 3 * fineLocalMeanTimeConstant (1 / 32) 16 * (h * S.d1) ≤ 3 * S.L2 * (2 / S.L2 ^ 5) :=
      mul_le_mul (by linarith) hhd (by positivity) (by positivity)
    have h2' : 3 * S.L2 * (2 / S.L2 ^ 5) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (24 : ℝ) ≤ S.L2 ^ 4 := by
        have : (147460 : ℝ) ^ 4 ≤ S.L2 ^ 4 := pow_le_pow_left₀ (by norm_num) hbig 4
        nlinarith [(by norm_num : (24 : ℝ) ≤ 147460 ^ 4)]
      have : 24 * S.L2 ≤ S.L2 ^ 4 * S.L2 := by nlinarith
      nlinarith [show S.L2 ^ 5 = S.L2 ^ 4 * S.L2 by ring]
    exact mul_le_mul_of_nonneg_right (h1.trans h2') hs.le
  have hoff2 : fineLocalMeanSpaceConstant (1 / 32) 16 * δ * S.d1 ≤ (1 / 4) * Real.sqrt S.d1 := by
    have e : fineLocalMeanSpaceConstant (1 / 32) 16 * δ * S.d1 =
        fineLocalMeanSpaceConstant (1 / 32) 16 * (δ * Real.sqrt S.d1) * Real.sqrt S.d1 := by
      have : S.d1 = Real.sqrt S.d1 * Real.sqrt S.d1 := hss.symm
      calc _ = fineLocalMeanSpaceConstant (1 / 32) 16 * δ * (Real.sqrt S.d1 * Real.sqrt S.d1) := by
            rw [← this]
        _ = _ := by ring
    rw [e]
    have h1 : fineLocalMeanSpaceConstant (1 / 32) 16 * (δ * Real.sqrt S.d1) ≤ S.L2 * (2 / S.L2 ^ 3) :=
      mul_le_mul (by linarith) hδ (by positivity) hL2.le
    have h2' : S.L2 * (2 / S.L2 ^ 3) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show S.L2 ^ 3 = S.L2 ^ 2 * S.L2 by ring]
    exact mul_le_mul_of_nonneg_right (h1.trans h2') hs.le
  have hoff : fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
      fineLocalMeanSpaceConstant (1 / 32) 16 * δ * S.d1 ≤ Real.sqrt S.d1 := by linarith
  have hoff0 : 0 ≤ fineLocalMeanTimeConstant (1 / 32) 16 * (3 * h) * (S.d1 * Real.sqrt S.d1) +
      fineLocalMeanSpaceConstant (1 / 32) 16 * δ * S.d1 := by positivity
  have hsq := pow_le_pow_left₀ hoff0 hoff 2
  have hsq' : (Real.sqrt S.d1) ^ 2 = S.d1 := Real.sq_sqrt hd.le
  have htol := tol_ge_half_d2 S hlo h2
  have hd2 : S.d2 = S.L2 * S.d1 := rfl
  have hDd : fineLocalCovConstant (1 / 32) 16 * S.d1 ≤ S.L1 * S.d1 := mul_le_mul_of_nonneg_right hD hd.le
  nlinarith [mul_le_mul_of_nonneg_right hL12 hd.le]

/-- The two Euler look-ahead margins `hε`, `hjeff` of `rhoGood_of_local`. -/
theorem euler_margins {h : ℝ} (hlo : S.hF ≤ h) (h2 : h ≤ 2 * S.hF) :
    160 * (Real.exp (3 * h) ^ 2 - 1) * 16 * S.d1 ≤ 1 / 32 ∧
    1792 * ((Real.exp (3 * h) ^ 2 - 1) * ((5 / 2) * 16 * S.d1) / (1 / 32)) ^ 2 ≤ 2 / S.L2 := by
  have hd := S.d1_pos
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hh := h_pos S hlo
  have hhd := h_d1_le_two S h2
  have hhx : h ≤ 1 / S.L2 ^ 5 * 2 := by
    have h1 : h ≤ 2 * (1 / S.L2 ^ 5) := by
      have hh' := S.sched.hF_pos
      have e := S.sched.retainedCal_hF_mul_d1
      have : S.hF ≤ S.hF * S.d1 := by
        have : (1 : ℝ) ≤ S.d1 := hd1_one S
        nlinarith
      rw [e] at this
      linarith
    linarith
  have hL5 : (100000000 : ℝ) ≤ S.L2 ^ 5 := by
    have : (147460 : ℝ) ^ 5 ≤ S.L2 ^ 5 := pow_le_pow_left₀ (by norm_num) hbig 5
    nlinarith [(by norm_num : (100000000 : ℝ) ≤ 147460 ^ 5)]
  have h6 : 6 * h ≤ 1 := by
    have : 1 / S.L2 ^ 5 ≤ 1 / 100000000 := one_div_le_one_div_of_le (by norm_num) hL5
    linarith
  have hexp : Real.exp (3 * h) ^ 2 = Real.exp (6 * h) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hE := exp_sub_one_le_three_mul (by linarith : 0 ≤ 6 * h) h6
  have hE0 : 0 ≤ Real.exp (6 * h) - 1 := by linarith [Real.one_le_exp (by linarith : 0 ≤ 6 * h)]
  rw [hexp]
  set E := Real.exp (6 * h) - 1 with hEdef
  have hEd : E * S.d1 ≤ 18 * (h * S.d1) := by nlinarith
  have hEd2 : E * S.d1 ≤ 36 / S.L2 ^ 5 := by
    have : 18 * (h * S.d1) ≤ 18 * (2 / S.L2 ^ 5) := by nlinarith
    have e : 18 * (2 / S.L2 ^ 5) = 36 / S.L2 ^ 5 := by ring
    linarith
  refine ⟨?_, ?_⟩
  · have e : 160 * E * 16 * S.d1 = 2560 * (E * S.d1) := by ring
    rw [e]
    have : 2560 * (36 / S.L2 ^ 5) ≤ 1 / 32 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  · have e : E * (5 / 2 * 16 * S.d1) / (1 / 32) = 1280 * (E * S.d1) := by ring
    rw [e]
    have h1 : 1280 * (E * S.d1) ≤ 1280 * (36 / S.L2 ^ 5) := by nlinarith
    have h2' : 0 ≤ 1280 * (E * S.d1) := by positivity
    have h3 := pow_le_pow_left₀ h2' h1 2
    have h4 : (1280 * (36 / S.L2 ^ 5)) ^ 2 = 2123366400 / S.L2 ^ 10 := by
      field_simp; ring
    rw [h4] at h3
    have h5 : 1792 * (2123366400 / S.L2 ^ 10) ≤ 2 / S.L2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hL2]
      have : (1792 * 2123366400 : ℝ) ≤ 2 * S.L2 ^ 9 := by
        have : (147460 : ℝ) ^ 9 ≤ S.L2 ^ 9 := pow_le_pow_left₀ (by norm_num) hbig 9
        nlinarith [(by norm_num : (1792 * 2123366400 : ℝ) ≤ 2 * 147460 ^ 9)]
      nlinarith [show S.L2 ^ 10 = S.L2 ^ 9 * S.L2 by ring]
    nlinarith

end LastCoarse

/-- **The exact-score comparison certificates at the last coarse scale** (`lem:last-coarse-acceptance`, exact side).
For admissible data `S` with nominal moment constants `(c_m, C_m) = (1/32, 16)`, a coarse step size
`h_f ≤ h ≤ min{2 h_f, h_c}`, the starting event `PosteriorExpMoment prior s z (1/32) (16 d₁)` and the own-centered
exponential moments `(1/32, 16 d₁)` at the Euler look-ahead point and at the auxiliary points (the interface to
`lem:forward-posterior-moments`), the record-free certificate hypotheses `RhoGood` of the exact-score comparison at `ρ_J`
(covariance, mean displacement, KL/Jeffreys at the Euler look-ahead point; second moment test certificates and moments at the
auxiliary points of every row) hold for **every** row `m ≤ J`, with no executed test.  Margins: `δ √d₁ ≤ 2/𝔏₂³ ≤ c₁`,
`D d₁ + (…)² ≤ 3 L_h` (`O(d₁) ≪ L_h`). -/
theorem lastCoarse_rhoGood (S : DirApproxSchedData) (cρ : ℝ) [RhoJOK S.J cρ]
    (hcm : S.X.cm = 1 / 32) (hCm : S.X.Cm = 16) {h : ℝ} (hlo : S.hF ≤ h) (hhi : h ≤ S.hC)
    (h2 : h ≤ 2 * S.hF)
    (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]
    (z : EuclideanSpace ℝ (Fin S.data.d)) (s : ℝ)
    (hstart : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1))
    (hmE : PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) (1 / 32) (16 * S.d1))
    (hmA : ∀ (k : Fin S.J) (a : HullIndex S.J),
      PosteriorExpMoment prior (s + 3 * h)
        (coarsePotentialPoint cρ S.sched.common.two_le_J prior s h S.X.Cstar z (k, a)) (1 / 32) (16 * S.d1)) :
    ∀ m : ℕ, m ≤ S.J → RhoGood cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h)
      S.L2 S.d1 z m := by
  have hL2 := S.L2_pos
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := S.L2_ge_big
      nlinarith
    linarith
  obtain ⟨hε, hjeff⟩ := LastCoarse.euler_margins S hlo h2
  exact rhoGood_of_local prior cρ S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z
    (S.scale hlo hhi) (S.three_h_le_log_two hlo hhi) S.X.Cstar_ge heps hepsL hstart (LastCoarse.hd1_one S)
    (LastCoarse.tau_margin S hcm hCm hlo h2) (LastCoarse.delta_margin S hcm hCm hlo hhi h2)
    (LastCoarse.num_margin S hcm hCm hlo hhi h2) hε hjeff hmE hmA

end SqrtDiffusion.Algorithm.DirectApprox
