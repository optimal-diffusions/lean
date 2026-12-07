import SqrtDiffusion.Parameters.RetainedTrajectoryBudget

/-! # The retained schedule supplies the trajectory scale and all its guards (Track D)

Retained analogue of `ExactSchedule.coarseTrajectory_scale` (`CoarseTrajectoryScale.lean`).

* `RetainedTrajectoryGuards`: the Prop-valued bundle of every scalar guard that the retained
  real-variable comparison needs (`prop:approximate-exact-counterpart`, `lem:trajectory-neighborhood`,
  `lem:scaled-coefficient-bounds`), as proved in `RetainedTrajectoryBudget.lean` from the scale structure.
* `ReferenceSchedule.retainedTrajScale_of_schedule`: for the retained `ReferenceSchedule`, under
  `RetainedTrajectoryCalibration c A Cs` and `4 ≤ C_*`, **every** step `0 < h ≤ h_c` (coarse
  `h_f < h ≤ h_c` and fine `h ≤ h_f`, in both orders of `h_c, h_f`) satisfies `RetainedTrajectoryScale`
  with `L = L_h`, `ℓ = Kl 𝔏₁^ml`, `c_ρ = A.cRho`.
* `ReferenceSchedule.retainedTrajScale_guards`: hence all guards.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open SqrtDiffusion.Posterior

/-- The bundle of all scalar guards of the retained real-variable comparison.  Each field is a
conclusion proved in `RetainedTrajectoryBudget.lean`; no field is an assumption of the analysis. -/
structure RetainedTrajectoryGuards (J : ℕ) (b d1 h L ℓ Cs cρ : ℝ) : Prop where
  /-- `h ≤ 1/2`, so `e^h ≤ 2` and `e^h − 1 ≤ 2h` (Picard Jacobian lemmas). -/
  step_half : h ≤ 1 / 2
  /-- `3h ≤ log 2`: the Euler look-ahead `v₁ = e^{3h} ≤ 2` and the geometry of
  `retainedHull_coefficients_on_mesh` (`h3`). -/
  lookahead : 3 * h ≤ Real.log 2
  exp_lookahead : Real.exp (3 * h) ≤ 2
  /-- `ω_{u_+} = sinh(3h) ≤ 6h`. -/
  sinh_lookahead : Real.sinh (3 * h) ≤ 6 * h
  /-- `4 ≤ Λ = 4 + 2H_{J-1} ≤ 3J`. -/
  lebesgue : 4 ≤ retainedTrajScaleLam J ∧ retainedTrajScaleLam J ≤ 3 * (J : ℝ)
  /-- The numerical hypotheses of `PositiveTrajectoryTested` for `(L, D, Q, δ) = (ℓL, ℓd1, Q, δ)`. -/
  cov_scale_pos : 0 < ℓ * L
  moment_one_le : 1 ≤ ℓ * d1
  Q_nonneg : 0 ≤ retainedTrajScaleQ J b ℓ
  Q_small : retainedTrajScaleQ J b ℓ ≤ trajKLThreshold
  delta_nonneg : 0 ≤ retainedTrajScaleDelta J b ℓ h L Cs cρ
  /-- `TiltSmall` (positive form) for `‖c_u‖ ≤ 17|u−s|h ≤ 18h²`. -/
  tilt : 64 * (18 * h ^ 2) * (retainedTrajScaleDbar J b d1 h L ℓ Cs cρ +
    Real.log (16 / ((1 / 80) * min 1 (ℓ * L)))) ≤ 1 / 80
  epsilon_sq : 3584 * (1440 * h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2 ≤
    32 * interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ
  hullM : 32 * interpolationRemainderConstant 2 * (1 / 2) * retainedTrajScaleQ J b ℓ +
    3584 * (1440 * h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2 ≤
    64 * interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ
  /-- Displacements: `ω_{u_+}|β_g| ≤ sinh(3h) Coeff ≤ δ ≤ 1/16`, candidate `|𝒰ζ| ≤ δ`. -/
  delta_sq : retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 ≤ 1 / 256
  delta_le : retainedTrajScaleDelta J b ℓ h L Cs cρ ≤ 1 / 16
  sinh_coeff : Real.sinh (3 * h) * retainedTrajScaleCoeff J b ℓ L Cs cρ ≤
    retainedTrajScaleDelta J b ℓ h L Cs cρ
  cand_disp : retainedTrajScaleKop J h * h * retainedTrajScaleNode J b ℓ L ≤
    retainedTrajScaleDelta J b ℓ h L Cs cρ
  /-- `β_gβ_gᵀ ⪯ Loewner · C_s` with `Loewner ≤ 1` (the manuscript's `𝔏₁^C/𝔏₂`). -/
  loewner : retainedTrajScaleLoewner J b ℓ Cs cρ ≤ 1
  /-- Jacobians: `κ = Λ²e^h h L_hull ≤ 1/16`, operator deviation `≤ 1/3`, Frobenius deviation `≤ 1/4`. -/
  kappa : retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L ≤ 1 / 16
  opDev : retainedTrajScaleOpDev J h ℓ L ≤ 1 / 3
  frobDev : retainedTrajScaleFrobDev J h ℓ L ≤ 1 / 4
  candJac : retainedTrajScaleCandJac J h ℓ L ≤ 1 / 4
  auxJac : retainedTrajScaleAuxJac J h ℓ L Cs cρ ≤ 1 / b ^ 3
  candJac_le_auxJac : retainedTrajScaleCandJac J h ℓ L ≤ retainedTrajScaleAuxJac J h ℓ L Cs cρ
  /-- `|r_s·Δ − tr D_zΔ| ≲ 𝔏₂⁻¹` at an auxiliary point. -/
  traceDisp : retainedTrajScaleTraceDisp J b d1 h L ℓ Cs cρ ≤ 1 / 16
  /-- The four-term density remainder of `eq:query-density`. -/
  density_remainder : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 3 * h →
    4 * (τ ^ 2 * (80 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ + (ℓ * L) ^ 2) +
      retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 +
      retainedTrajScaleAuxJac J h ℓ L Cs cρ ^ 2) ≤ 1 / 2

namespace RetainedTrajectoryScale
variable {J : ℕ} {b d1 h L ℓ Cs cρ : ℝ} (p : RetainedTrajectoryScale J b d1 h L ℓ Cs cρ)
include p

theorem coeff_nonneg : 0 ≤ retainedTrajScaleCoeff J b ℓ L Cs cρ := by
  have h1 : 0 ≤ retainedTrajScaleNode J b ℓ L := node_nonneg
  have h2 : 0 ≤ retainedTrajScaleLam J := by linarith [p.Lam_bounds.1]
  have h3 : 0 ≤ Cs * Real.exp cρ := by linarith [p.S_ge]
  have h4 := p.J_pos
  unfold retainedTrajScaleCoeff
  positivity

theorem sinh_coeff_le : Real.sinh (3 * h) * retainedTrajScaleCoeff J b ℓ L Cs cρ ≤
    retainedTrajScaleDelta J b ℓ h L Cs cρ := by
  have hs := retainedTrajScale_sinh_le p.step_pos.le p.three_h_le_log_two
  unfold retainedTrajScaleDelta
  exact mul_le_mul_of_nonneg_right hs p.coeff_nonneg

/-- **All guards** from the scale structure. -/
theorem guards : RetainedTrajectoryGuards J b d1 h L ℓ Cs cρ where
  step_half := p.h_le_half
  lookahead := p.three_h_le_log_two
  exp_lookahead := by
    calc Real.exp (3 * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr p.three_h_le_log_two
      _ = 2 := Real.exp_log (by norm_num)
  sinh_lookahead := retainedTrajScale_sinh_le p.step_pos.le p.three_h_le_log_two
  lebesgue := p.Lam_bounds
  cov_scale_pos := p.ellL_pos
  moment_one_le := by nlinarith [p.loss, p.intrinsic]
  Q_nonneg := p.Q_nonneg
  Q_small := p.Q_le_threshold
  delta_nonneg := p.delta_nonneg
  tilt := p.tilt_guard
  epsilon_sq := p.epsilon_sq_guard
  hullM := p.hullM_le
  delta_sq := p.delta_sq_le
  delta_le := p.delta_le
  sinh_coeff := p.sinh_coeff_le
  cand_disp := p.cand_disp_le_delta
  loewner := p.loewner_le_one
  kappa := p.kappa_le_sixteenth
  opDev := p.opDev_le
  frobDev := p.frobDev_le
  candJac := p.candJac_le
  auxJac := p.auxJac_le
  candJac_le_auxJac := p.candJac_le_auxJac
  traceDisp := p.traceDisp_le
  density_remainder := fun τ h0 h1 => p.density_remainder_le h0 h1


/-- Convenience form of `tilt`: any Euler-offset coefficient with `‖c‖ ≤ 18h²`
(`‖c_u‖ ≤ 17|u−s|h`, real `u ∈ [s, s+h]` or `u ∈ E_ρ(I_ι)`, `ρ ≤ 21/20`) satisfies the hypothesis
`64‖c‖(positiveTrajectoryBudget L D Q δ + log(16/((1/80) min 1 L))) ≤ 1/80` of
`positiveTrajectory_hull_control`, with `(L, D, Q, δ) = (ℓL, ℓd1, Q, δ)`. -/
theorem tilt_of_norm_le {cn : ℝ} (hcn : cn ≤ 18 * h ^ 2) :
    64 * cn * (positiveTrajectoryBudget (ℓ * L) (ℓ * d1) (retainedTrajScaleQ J b ℓ)
      (retainedTrajScaleDelta J b ℓ h L Cs cρ) +
      Real.log (16 / ((1 / 80) * min 1 (ℓ * L)))) ≤ 1 / 80 := by
  have hD0 := p.Dbar_nonneg
  have hlog : 0 ≤ Real.log (16 / ((1 / 80) * min 1 (ℓ * L))) := by
    apply Real.log_nonneg
    have hm : min 1 (ℓ * L) = 1 := min_eq_left p.one_le_ellL
    rw [hm]; norm_num
  have hB : 0 ≤ positiveTrajectoryBudget (ℓ * L) (ℓ * d1) (retainedTrajScaleQ J b ℓ)
      (retainedTrajScaleDelta J b ℓ h L Cs cρ) +
      Real.log (16 / ((1 / 80) * min 1 (ℓ * L))) := by
    have : positiveTrajectoryBudget (ℓ * L) (ℓ * d1) (retainedTrajScaleQ J b ℓ)
      (retainedTrajScaleDelta J b ℓ h L Cs cρ) = retainedTrajScaleDbar J b d1 h L ℓ Cs cρ := rfl
    linarith
  calc 64 * cn * _ ≤ 64 * (18 * h ^ 2) * _ :=
        mul_le_mul_of_nonneg_right (by linarith) hB
    _ ≤ 1 / 80 := p.tilt_guard

/-- Convenience form of `hullM`: the remainder `M' = 32 C(2) S Jkl + 3584 ε²`,
`ε = ‖c‖ Dbar/(1/80)`, of `positiveTrajectory_hull_control` is at most `64 C(2) Q` when
`‖c‖ ≤ 18h²`, `S = ∑ Re σ ≤ 1/2` and `Jkl ≤ Q`. -/
theorem remainder_le {cn S Jkl : ℝ} (hcn0 : 0 ≤ cn) (hcn : cn ≤ 18 * h ^ 2)
    (hS : S ≤ 1 / 2) (hJ0 : 0 ≤ Jkl) (hJ : Jkl ≤ retainedTrajScaleQ J b ℓ) :
    32 * interpolationRemainderConstant 2 * S * Jkl +
      3584 * (cn * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ / (1 / 80)) ^ 2 ≤
    64 * interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ := by
  have hC := one_le_interpolationRemainderConstant_two
  have hD0 := p.Dbar_nonneg
  have hQ0 := p.Q_nonneg
  have h1 : 32 * interpolationRemainderConstant 2 * S * Jkl ≤
      32 * interpolationRemainderConstant 2 * (1 / 2) * retainedTrajScaleQ J b ℓ := by
    have hC0 : 0 ≤ 32 * interpolationRemainderConstant 2 := by linarith
    have h3 := mul_le_mul hS hJ hJ0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith [mul_le_mul_of_nonneg_left h3 hC0]
  have hε0 : 0 ≤ cn * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ / (1 / 80) := by positivity
  have hε : cn * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ / (1 / 80) ≤
      1440 * h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ := by
    rw [div_div_eq_mul_div, div_one]
    nlinarith [mul_le_mul_of_nonneg_right hcn hD0]
  have h2 : 3584 * (cn * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ / (1 / 80)) ^ 2 ≤
      3584 * (1440 * h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2 := by
    gcongr
  have := p.hullM_le
  linarith

end RetainedTrajectoryScale

/-- Summing a per-point `KL ≤ ℓ/b` over `n = 2J` tested posteriors stays within `Q = 2Jℓ/b`. -/
theorem retainedTrajScale_kl_sum_le {J : ℕ} {b ℓ : ℝ} (hb : 0 < b) (hℓ : 0 ≤ ℓ) {κ : Type*}
    [Fintype κ] (hcard : Fintype.card κ = 2 * J) (k : κ → ENNReal)
    (hk : ∀ i, k i ≤ ENNReal.ofReal (ℓ / b)) :
    ∑ i, k i ≤ ENNReal.ofReal (retainedTrajScaleQ J b ℓ) := by
  have h1 : ∑ i, k i ≤ (Finset.univ : Finset κ).card • ENNReal.ofReal (ℓ / b) :=
    Finset.sum_le_card_nsmul _ _ _ (fun i _ => hk i)
  rw [Finset.card_univ, hcard, nsmul_eq_mul] at h1
  refine h1.trans (le_of_eq ?_)
  unfold retainedTrajScaleQ
  have hq : 0 ≤ ℓ / b := div_nonneg hℓ hb.le
  rw [show (2 * (J : ℝ) * ℓ / b) = (2 * J : ℕ) * (ℓ / b) by push_cast; ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

namespace ReferenceSchedule
variable {c : Constants} {data : ProblemData}

/-- The generic loss `ℓ = Kl 𝔏₁^ml` of `RetainedAnalysis`: every fixed certificate constant and
every `𝔏₁^C` of the manuscript's `≲_log` is at most `ℓ`. -/
def retainedTrajScaleLoss (p : ReferenceSchedule c data) (A : RetainedAnalysis) : ℝ :=
  A.Kl * p.common.L1 ^ A.ml

theorem retainedTrajScale_two_le_J (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    (hc : RetainedCalibration c A) : 2 ≤ p.common.J := by
  have h104 := p.common.retainedCal_hundred_le_L1 A hc
  have hC0 := c.one_le_C0
  have hJ : c.C0 * p.common.L1 ≤ p.common.J := p.common.J_bounds.1
  have hr : (2 : ℝ) ≤ p.common.J := by
    have : p.common.L1 ≤ c.C0 * p.common.L1 := by nlinarith
    linarith
  exact_mod_cast hr

/-- **The retained schedule is a `RetainedTrajectoryScale`** at every step `0 < h ≤ h_c` (coarse
`h_f < h ≤ h_c` and fine `h ≤ h_f`; if `h_c < h_f` every step is fine), for
`J = ⌈C₀𝔏₁⌉`, `b = 𝔏₂`, `L = L_h`, `ℓ = Kl 𝔏₁^ml`, `c_ρ = c_ρ` of `RetainedAnalysis`, any `C_* ≥ 4`. -/
theorem retainedTrajScale_of_schedule (p : ReferenceSchedule c data) (A : RetainedAnalysis)
    {Cs : ℝ} (hCs : 4 ≤ Cs) (hc : RetainedTrajectoryCalibration c A Cs) {h : ℝ} (hh : 0 < h)
    (hhi : h ≤ p.hC) :
    RetainedTrajectoryScale p.common.J p.common.L2 p.common.d1 h (p.tolerance h)
      (p.retainedTrajScaleLoss A) Cs A.cRho := by
  have hd2 : p.common.d1 ≤ p.common.d2 := by
    have := p.common.one_lt_L2
    have := p.common.d1_pos
    unfold Common.d2
    nlinarith
  have hL2 := p.common.L2_pos
  exact
    { nodes := p.retainedTrajScale_two_le_J A hc.1
      intrinsic := p.common.one_lt_d1.le
      step_pos := hh
      loss := p.common.retainedCal_one_le_loss A
      tolerance_one := (p.retainedCal_tolerance_range hhi).1
      aux_scale := hCs
      rho_nonneg := A.cRho_pos.le
      step := hhi.trans p.retainedCal_hC_le_inv_L2_pow
      product := p.step_mul_tolerance_le hh
      step_square := by
        have h1 := p.retainedCal_h_sq_mul_d2_le hh.le hhi
        have h2 : h ^ 2 * p.common.d1 ≤ h ^ 2 * p.common.d2 :=
          mul_le_mul_of_nonneg_left hd2 (sq_nonneg h)
        exact h2.trans h1
      budget := p.common.retainedTrajScale_budget A hc }

/-- All guards of the retained real-variable comparison at every step `0 < h ≤ h_c`. -/
theorem retainedTrajScale_guards (p : ReferenceSchedule c data) (A : RetainedAnalysis) {Cs : ℝ}
    (hCs : 4 ≤ Cs) (hc : RetainedTrajectoryCalibration c A Cs) {h : ℝ} (hh : 0 < h)
    (hhi : h ≤ p.hC) :
    RetainedTrajectoryGuards p.common.J p.common.L2 p.common.d1 h (p.tolerance h)
      (p.retainedTrajScaleLoss A) Cs A.cRho :=
  (p.retainedTrajScale_of_schedule A hCs hc hh hhi).guards

/-! ### The two regimes of the retained schedule -/

/-- Coarse steps `h_f < h ≤ h_c`: `h L_h = 𝔏₂⁻⁴` exactly, `L_h = 1/(𝔏₂⁴ h)`. -/
theorem retainedTrajScale_coarse_product (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h)
    (hf : p.hF ≤ h) : h * p.tolerance h = 1 / p.common.L2 ^ 4 :=
  p.step_mul_tolerance_eq hh hf

theorem retainedTrajScale_coarse_tolerance (p : ReferenceSchedule c data) {h : ℝ} (hf : p.hF ≤ h) :
    p.tolerance h = 1 / (p.common.L2 ^ 4 * h) := by
  unfold tolerance localTolerance
  rw [max_eq_left hf]

/-- Fine steps `h ≤ h_f`: `L_h = 𝔡₂` and `h L_h = h 𝔡₂ ≤ 𝔏₂⁻⁴`. -/
theorem retainedTrajScale_fine_tolerance (p : ReferenceSchedule c data) {h : ℝ} (hf : h ≤ p.hF) :
    p.tolerance h = p.common.d2 := p.fine_tolerance hf

theorem retainedTrajScale_fine_product (p : ReferenceSchedule c data) {h : ℝ} (hh : 0 < h)
    (_hf : h ≤ p.hF) : h * p.tolerance h ≤ 1 / p.common.L2 ^ 4 :=
  p.step_mul_tolerance_le hh

/-- In both regimes `1 ≤ L_h ≤ 𝔡₂` for `0 < h ≤ h_c`. -/
theorem retainedTrajScale_tolerance_range (p : ReferenceSchedule c data) {h : ℝ} (hhi : h ≤ p.hC) :
    1 ≤ p.tolerance h ∧ p.tolerance h ≤ p.common.d2 :=
  p.retainedCal_tolerance_range hhi


end ReferenceSchedule

/-- **Non-vacuity.**  For every `Constants`, `RetainedAnalysis`, `C_* ≥ 4` and every problem data
there is a retained schedule (`n₀ = 𝔡*`) for the calibrated constants
`calibrateRetainedTrajectory c A C_*`, and all guards hold at every step `0 < h ≤ h_c`. -/
theorem retainedTrajScale_exists (c : Constants) (A : RetainedAnalysis) {Cs : ℝ} (hCs : 4 ≤ Cs)
    (data : ProblemData) :
    ∃ p : ReferenceSchedule (calibrateRetainedTrajectory c A Cs) data,
      ∀ h : ℝ, 0 < h → h ≤ p.hC →
        RetainedTrajectoryGuards p.common.J p.common.L2 p.common.d1 h (p.tolerance h)
          (p.retainedTrajScaleLoss A) Cs A.cRho := by
  have h1 := data.one_le_dstar
  have hs : Real.sqrt data.dstar ≤ data.dstar := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  let p : ReferenceSchedule (calibrateRetainedTrajectory c A Cs) data :=
    ⟨data.dstar, hs, le_rfl⟩
  exact ⟨p, fun h hh hhi =>
    p.retainedTrajScale_guards A hCs (calibrateRetainedTrajectory_calibrated c A Cs) hh hhi⟩

end SqrtDiffusion.Parameters
