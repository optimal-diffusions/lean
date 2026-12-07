import SqrtDiffusion.Parameters.RetainedTrajectoryScale
import SqrtDiffusion.Predictor.PicardContractionAbstract

/-! # Budgets of the retained real-variable comparison, from the scale structure (Track D)

Every statement is a scalar inequality proved from `RetainedTrajectoryScale` alone (no `≲_log`; explicit
powers of `b = 𝔏₂`).  The manuscript relations of the proof of `prop:approximate-exact-counterpart`
(snapshot 4398--4480) and `lem:scaled-coefficient-bounds` (3632ff) and their forms here:

| manuscript | here |
| --- | --- |
| `J_* ≲ 𝔏₂⁻¹`, `n ≲_log 1` (`KL` budget below `trajKLThreshold`) | `Q_le_threshold` |
| `64‖c‖(D' + log(16/θ')) ≤ θ'`, `‖c‖ ≤ 17|u-s|h` (`TiltSmall`, positive form) | `tilt_guard` |
| `3584 ε² ≲ Q`, `M ≲ Q` | `epsilon_sq_guard`, `hullM_le` |
| `|β_g| ≲_log √(L_h/𝔏₂)`, `ω_{u_+}|β_g| ≲ h√(L_h/𝔏₂)` | `Node`, `Coeff`, `delta_eq`, `delta_le` |
| `β_gβ_gᵀ ⪯ (𝔏₁^C/𝔏₂) C_s` | `loewner_le_one` (the constant is `retainedTrajScaleLoewner`) |
| `hL_h ≪_log 1`, `|D_zΔ|_F ≲_log hL_h`, `κ_Pic ≤ 1/4` | `kappa_le`, `opDev_le`, `frobDev_le`, `candJac_le`, `auxJac_le` |
| `|r_s·Δ − tr D_zΔ| ≲_log 𝔏₂⁻¹` | `traceDisp_le` |
| four-term density remainder `4(τ² tr C_s + τ²|C_s|_F² + |Δ|² + |D|_F²) ≤ 1/2` | `density_remainder_le` |
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open SqrtDiffusion.Posterior

theorem retainedTrajScaleLam_bounds {J : ℕ} (hJ : 2 ≤ J) :
    4 ≤ retainedTrajScaleLam J ∧ retainedTrajScaleLam J ≤ 3 * (J : ℝ) := by
  refine ⟨Predictor.four_le_retainedLebesgue _, ?_⟩
  have hl := Predictor.retainedLebesgue_le_log (J - 1)
  have hn : (1 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J - 1 by omega)
  have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hlog := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hn)
  have hj : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  unfold retainedTrajScaleLam
  rw [hcast] at hlog hl
  linarith

theorem retainedTrajScaleKop_eq (J : ℕ) (h : ℝ) :
    retainedTrajScaleKop J h = retainedTrajScaleLam J ^ 2 * Real.exp h := rfl

/-- The log-free constant `4 Λ e^h` of the exact-score nodal operator is at most `Λ² e^h`, so every
guard below for `Λ²e^h` covers it. -/
theorem retainedTrajScale_logfree_le_kop {J : ℕ} (hJ : 2 ≤ J) (h : ℝ) :
    4 * retainedTrajScaleLam J * Real.exp h ≤ retainedTrajScaleKop J h := by
  have h4 := (retainedTrajScaleLam_bounds hJ).1
  rw [retainedTrajScaleKop_eq]
  have he := Real.exp_pos h
  nlinarith [mul_pos he (by linarith : (0 : ℝ) < retainedTrajScaleLam J)]

/-- `ω_{u_+} = sinh(3h) ≤ 6h` for `3h ≤ log 2`. -/
theorem retainedTrajScale_sinh_le {h : ℝ} (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) :
    Real.sinh (3 * h) ≤ 6 * h := by
  have h1 := Predictor.retained_sinh_le_mul_exp (by linarith : 0 ≤ 3 * h)
  have h2 : Real.exp (3 * h) ≤ 2 := by
    calc Real.exp (3 * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h3
      _ = 2 := Real.exp_log (by norm_num)
  nlinarith

namespace RetainedTrajectoryScale
variable {J : ℕ} {b d1 h L ℓ Cs cρ : ℝ} (p : RetainedTrajectoryScale J b d1 h L ℓ Cs cρ)
include p

/-! ### Elementary facts -/

theorem Lam_bounds : 4 ≤ retainedTrajScaleLam J ∧ retainedTrajScaleLam J ≤ 3 * (J : ℝ) :=
  retainedTrajScaleLam_bounds p.nodes

theorem Lam_sq_le : retainedTrajScaleLam J ^ 2 ≤ 9 * (J : ℝ) ^ 2 := by
  have h0 : 0 ≤ retainedTrajScaleLam J := by linarith [p.Lam_bounds.1]
  nlinarith [p.Lam_bounds.2]

theorem h_le_inv : h ≤ 1 / b := by
  refine p.step.trans ?_
  exact one_div_le_one_div_of_le p.b_pos (le_self_pow₀ p.one_le_b (by norm_num))

theorem h_small : h ≤ 1 / 64000000000000 :=
  p.h_le_inv.trans (one_div_le_one_div_of_le (by norm_num) p.b_big)

theorem h_le_half : h ≤ 1 / 2 := p.h_small.trans (by norm_num)

theorem three_h_le_log_two : 3 * h ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  have := p.h_small
  linarith

theorem exp_h_le_two : Real.exp h ≤ 2 := by
  have := Predictor.exp_le_one_add_two_mul p.step_pos.le p.h_le_half
  have := p.h_le_half
  linarith

theorem exp_h_sub_one_le : Real.exp h - 1 ≤ 2 * h := by
  have := Predictor.exp_le_one_add_two_mul p.step_pos.le p.h_le_half
  linarith

theorem loss_le : 1000000000000 * ℓ ≤ b := by
  have := p.mono_le 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using this

theorem hL_le : h * L ≤ 1 / b ^ 4 := p.product

theorem L_pos : 0 < L := by linarith [p.tolerance_one]

theorem ellL_pos : 0 < ℓ * L := mul_pos (by linarith [p.loss]) p.L_pos

theorem one_le_ellL : 1 ≤ ℓ * L := by nlinarith [p.loss, p.tolerance_one]

/-! ### The `KL` budget -/

theorem Q_nonneg : 0 ≤ retainedTrajScaleQ J b ℓ := by
  unfold retainedTrajScaleQ
  have := p.b_pos; have := p.J_pos; have := p.loss
  positivity

theorem Q_pos : 0 < retainedTrajScaleQ J b ℓ := by
  unfold retainedTrajScaleQ
  have := p.b_pos; have := p.J_pos; have := p.loss
  have : 0 < ℓ := by linarith
  positivity

/-- **`KL` budget**: `n·KL ≤ Q = 2Jℓ/b ≤ trajKLThreshold`, with `n = 2J` tested posteriors and the
per-point certificate `KL ≤ ℓ/b` (manuscript: `KL ≲ 𝔏₂⁻¹`, `n ≲_log 1`, `J_*` small). -/
theorem Q_le_threshold : retainedTrajScaleQ J b ℓ ≤ trajKLThreshold := by
  have hq := trajKLThreshold_pos
  have hB16 := (retainedTrajScaleB_terms Cs cρ).2.1
  have h16 : 16 ≤ trajKLThreshold * retainedTrajScaleB Cs cρ := by
    have h1 : 16 / trajKLThreshold ≤ retainedTrajScaleB Cs cρ :=
      le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) hB16
    rwa [div_le_iff₀ hq, mul_comm] at h1
  have hbud := p.budget
  have hJ := p.J_real
  have hl := p.loss
  have hB0 := retainedTrajScaleB_nonneg Cs cρ
  have hJl : ℓ * (J : ℝ) ≤ ℓ ^ 2 * (J : ℝ) ^ 6 := by
    have h1 : (J : ℝ) ≤ (J : ℝ) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h2 : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hl (by norm_num)
    exact mul_le_mul h2 h1 (by linarith) (by positivity)
  have hBJl : retainedTrajScaleB Cs cρ * (ℓ * (J : ℝ)) ≤ b :=
    (mul_le_mul_of_nonneg_left hJl hB0).trans hbud
  unfold retainedTrajScaleQ
  rw [div_le_iff₀ p.b_pos]
  have hJl0 : 0 ≤ ℓ * (J : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h16 hJl0]

theorem Q_le_half : retainedTrajScaleQ J b ℓ ≤ 1 / 2 :=
  p.Q_le_threshold.trans trajKLThreshold_le_half

/-! ### Centered nodal data and displacement -/

theorem node_sq : retainedTrajScaleNode J b ℓ L ^ 2 =
    256 * (interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ * (ℓ * L)) := by
  have hC : 0 ≤ interpolationRemainderConstant 2 := by
    linarith [one_le_interpolationRemainderConstant_two]
  have h0 : 0 ≤ interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ * (ℓ * L) :=
    mul_nonneg (mul_nonneg hC p.Q_nonneg) p.ellL_pos.le
  unfold retainedTrajScaleNode
  rw [mul_pow, Real.sq_sqrt h0]
  norm_num

omit p in
theorem node_nonneg : 0 ≤ retainedTrajScaleNode J b ℓ L := by
  unfold retainedTrajScaleNode
  positivity

theorem node_sq_eq : retainedTrajScaleNode J b ℓ L ^ 2 =
    512 * interpolationRemainderConstant 2 * (J : ℝ) * ℓ ^ 2 * L / b := by
  rw [p.node_sq]
  unfold retainedTrajScaleQ
  have := p.b_pos
  field_simp
  ring

theorem delta_nonneg : 0 ≤ retainedTrajScaleDelta J b ℓ h L Cs cρ := by
  unfold retainedTrajScaleDelta retainedTrajScaleCoeff
  have h1 : 0 ≤ retainedTrajScaleNode J b ℓ L := node_nonneg
  have h2 := p.step_pos
  have h3 : 0 ≤ retainedTrajScaleLam J := by linarith [p.Lam_bounds.1]
  have h4 : 0 ≤ Cs * Real.exp cρ := by linarith [p.S_ge]
  have h5 := p.J_pos
  positivity

omit p in
theorem delta_eq : retainedTrajScaleDelta J b ℓ h L Cs cρ =
    12 * (Cs * Real.exp cρ) * h * J * retainedTrajScaleLam J * retainedTrajScaleNode J b ℓ L := by
  unfold retainedTrajScaleDelta retainedTrajScaleCoeff
  ring

/-- `δ² ≤ 663552 · C(2) S² J⁵ ℓ² / b²` with `S = C_* e^{c_ρ}`. -/
theorem delta_sq_le : retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 ≤ 1 / 256 := by
  set S := Cs * Real.exp cρ with hS
  set C2 := interpolationRemainderConstant 2 with hC2
  have hb := p.b_pos
  have hC : 1 ≤ C2 := one_le_interpolationRemainderConstant_two
  have hS4 : 4 ≤ S := p.S_ge
  have hJ := p.J_real
  have hl := p.loss
  have hΛ := p.Lam_sq_le
  have hh0 := p.step_pos
  have hL0 := p.L_pos
  -- h² L ≤ 1/b
  have hh2L : h ^ 2 * L ≤ 1 / b := by
    have h14 : 1 / b ^ 4 ≤ 1 := by
      rw [div_le_one (pow_pos hb 4)]
      exact one_le_pow₀ p.one_le_b
    have h1 : h * (h * L) ≤ (1 / b) * 1 :=
      mul_le_mul p.h_le_inv (p.product.trans h14) (by positivity) (by positivity)
    nlinarith
  have hX := p.mono_le 1 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnode := p.node_sq_eq
  rw [delta_eq, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hnode]
  -- 144 S² h² J² Λ² · (512 C2 J ℓ² L / b)
  have hrew : (12:ℝ) ^ 2 * S ^ 2 * h ^ 2 * (J:ℝ) ^ 2 * retainedTrajScaleLam J ^ 2 *
      (512 * C2 * (J:ℝ) * ℓ ^ 2 * L / b) =
      73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 3) * retainedTrajScaleLam J ^ 2 * (h ^ 2 * L) / b := by
    ring
  rw [hrew]
  have hnn : 0 ≤ C2 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 3 := by positivity
  have hX' : C2 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 3 * (J:ℝ) ^ 2 ≤ b / 1000000000000 := by
    have : 1000000000000 * (C2 ^ 1 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 5) ≤ b := hX
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hstep : 73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 3) * retainedTrajScaleLam J ^ 2 * (h ^ 2 * L) / b ≤
      73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 3) * (9 * (J:ℝ) ^ 2) * (1 / b) / b := by
    gcongr
  refine hstep.trans ?_
  have : 73728 * (C2 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 3) * (9 * (J:ℝ) ^ 2) * (1 / b) / b =
      663552 * (C2 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 3 * (J:ℝ) ^ 2) / b ^ 2 := by
    field_simp
    ring
  rw [this, div_le_iff₀ (by positivity)]
  have hbb : (1 : ℝ) ≤ b ^ 2 := one_le_pow₀ p.one_le_b
  have h1 : 663552 * (C2 * S ^ 2 * ℓ ^ 2 * (J:ℝ) ^ 3 * (J:ℝ) ^ 2) ≤ 663552 * (b / 1000000000000) :=
    mul_le_mul_of_nonneg_left hX' (by norm_num)
  have h2 : b ≤ b ^ 2 := le_self_pow₀ p.one_le_b (by norm_num)
  nlinarith

theorem delta_le : retainedTrajScaleDelta J b ℓ h L Cs cρ ≤ 1 / 16 := by
  have h0 := p.delta_nonneg
  have h1 := p.delta_sq_le
  nlinarith


/-! ### The common-centre budget and the tilt guard -/

omit p in
theorem Dbar_eq : retainedTrajScaleDbar J b d1 h L ℓ Cs cρ =
    6 * (ℓ * d1) + retainedTrajScaleQ J b ℓ * (ℓ * L) +
      retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 := by
  unfold retainedTrajScaleDbar positiveTrajectoryBudget
  ring

theorem h_sq_le : h ^ 2 ≤ 1 / b ^ 14 := by
  calc h ^ 2 ≤ (1 / b ^ 7) ^ 2 := pow_le_pow_left₀ p.step_pos.le p.step 2
    _ = 1 / b ^ 14 := by rw [div_pow]; ring

theorem inv_pow_le_four {k : ℕ} (hk : 4 ≤ k) : 1 / b ^ k ≤ 1 / b ^ 4 :=
  one_div_le_one_div_of_le (pow_pos p.b_pos 4) (pow_le_pow_right₀ p.one_le_b hk)

theorem inv_pow_four_eq : 1 / b ^ 3 = b * (1 / b ^ 4) := by
  have := p.b_pos
  field_simp

theorem h_le_one : h ≤ 1 := p.h_le_half.trans (by norm_num)

theorem Dbar_nonneg : 0 ≤ retainedTrajScaleDbar J b d1 h L ℓ Cs cρ := by
  rw [Dbar_eq]
  have := p.Q_nonneg
  have := p.ellL_pos
  have := p.delta_nonneg
  have := p.loss
  have := p.intrinsic
  positivity

/-- `h² Dbar ≤ 1/b³`: the small-step budget of the common-centre moments. -/
theorem h2Dbar_le : h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ ≤ 1 / b ^ 3 := by
  have hb := p.b_pos
  have hℓ0 : 0 < ℓ := by linarith [p.loss]
  have hQ := p.Q_le_half
  have hQ0 := p.Q_nonneg
  have hδ := p.delta_sq_le
  have hh2 := p.h_sq_le
  have hsq := p.step_square
  have hprod := p.product
  have hloss := p.loss_le
  have h4 : 1 / b ^ 14 ≤ 1 / b ^ 4 := p.inv_pow_le_four (by norm_num)
  have h13 : 1 / b ^ 13 ≤ 1 / b ^ 4 := p.inv_pow_le_four (by norm_num)
  have h7 : 1 / b ^ 7 ≤ 1 := by
    rw [div_le_one (pow_pos hb 7)]; exact one_le_pow₀ p.one_le_b
  have e1 : 6 * ℓ * (h ^ 2 * d1) ≤ 6 * ℓ * (1 / b ^ 4) := by
    gcongr
    exact hsq.trans h13
  have e2 : retainedTrajScaleQ J b ℓ * ℓ * (h * (h * L)) ≤ 1 * ℓ * (1 / b ^ 4) := by
    have hX : h * (h * L) ≤ 1 * (1 / b ^ 4) :=
      mul_le_mul p.h_le_one hprod (by have := p.L_pos; have := p.step_pos; positivity) (by norm_num)
    have hQ1 : retainedTrajScaleQ J b ℓ ≤ 1 := hQ.trans (by norm_num)
    have hX0 : 0 ≤ h * (h * L) := by have := p.L_pos; have := p.step_pos; positivity
    gcongr
    simpa using hX
  have e3 : retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 * h ^ 2 ≤ ℓ * (1 / b ^ 4) := by
    have : retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 * h ^ 2 ≤ (1 / 256) * (1 / b ^ 4) :=
      mul_le_mul hδ (hh2.trans h4) (sq_nonneg h) (by norm_num)
    have h1b : 0 ≤ 1 / b ^ 4 := by positivity
    nlinarith [p.loss]
  have hrw : h ^ 2 * (6 * (ℓ * d1) + retainedTrajScaleQ J b ℓ * (ℓ * L) +
      retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2) =
      6 * ℓ * (h ^ 2 * d1) + retainedTrajScaleQ J b ℓ * ℓ * (h * (h * L)) +
        retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 * h ^ 2 := by ring
  rw [Dbar_eq, hrw, p.inv_pow_four_eq]
  have : 8 * ℓ ≤ b := by linarith
  nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 / b ^ 4)]

/-- **Tilt guard** (`TiltSmall`, positive form of `positiveTrajectory_hull_control`): with
`‖c_u‖ ≤ 17|u−s|h ≤ 18h²`, `64 ‖c‖ (Dbar + log(16/((1/80) min{1, L_cov}))) ≤ 1/80` for the common-centre
budget `Dbar` and `L_cov = ℓ L`. -/
theorem tilt_guard : 64 * (18 * h ^ 2) *
    (retainedTrajScaleDbar J b d1 h L ℓ Cs cρ +
      Real.log (16 / ((1 / 80) * min 1 (ℓ * L)))) ≤ 1 / 80 := by
  have hb := p.b_pos
  have hmin : min 1 (ℓ * L) = 1 := min_eq_left p.one_le_ellL
  rw [hmin]
  have hlog : Real.log (16 / ((1 / 80) * 1)) ≤ 1279 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / ((1 / 80) * 1))
    linarith
  have hD := p.h2Dbar_le
  have hh2 := p.h_sq_le
  have h3 : 1 / b ^ 14 ≤ 1 / b ^ 3 := one_div_le_one_div_of_le (pow_pos hb 3)
    (pow_le_pow_right₀ p.one_le_b (by norm_num))
  have hbig : (117964800 : ℝ) ≤ b ^ 3 := by
    have := p.b_big
    have : b ≤ b ^ 3 := le_self_pow₀ p.one_le_b (by norm_num)
    linarith
  have hh2' : h ^ 2 * Real.log (16 / ((1 / 80) * 1)) ≤ 1279 * (1 / b ^ 3) := by
    have hl0 : 0 ≤ Real.log (16 / ((1 / 80) * 1)) := Real.log_nonneg (by norm_num)
    calc h ^ 2 * Real.log (16 / ((1 / 80) * 1)) ≤ (1 / b ^ 3) * 1279 :=
          mul_le_mul (hh2.trans h3) hlog hl0 (by positivity)
      _ = _ := by ring
  have hfin : 64 * (18 * h ^ 2) * (retainedTrajScaleDbar J b d1 h L ℓ Cs cρ +
      Real.log (16 / ((1 / 80) * 1))) = 1152 * (h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) +
      1152 * (h ^ 2 * Real.log (16 / ((1 / 80) * 1))) := by ring
  rw [hfin]
  have hz : 1 / b ^ 3 ≤ 1 / 117964800 := one_div_le_one_div_of_le (by norm_num) hbig
  have : 1152 * (1 / b ^ 3) + 1152 * (1279 * (1 / b ^ 3)) ≤ 1 / 80 := by
    have : 1152 * (1 / b ^ 3) + 1152 * (1279 * (1 / b ^ 3)) = 1474560 * (1 / b ^ 3) := by ring
    rw [this]
    calc 1474560 * (1 / b ^ 3) ≤ 1474560 * (1 / 117964800) := by gcongr
      _ ≤ 1 / 80 := by norm_num
  nlinarith

/-- `3584 ε² ≤ 32 C(2) Q` for `ε = 1440 h² Dbar` (`‖c‖ ≤ 18h²`, exponent `1/80`):
the second term of the remainder `M'` of `positiveTrajectory_hull_control` is dominated by the first. -/
theorem epsilon_sq_guard : 3584 * (1440 * h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2 ≤
    32 * interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ := by
  have hb := p.b_pos
  have hD := p.h2Dbar_le
  have hD0 : 0 ≤ h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ := by
    have := p.Dbar_nonneg; positivity
  have hsq : (h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2 ≤ (1 / b ^ 3) ^ 2 :=
    pow_le_pow_left₀ hD0 hD 2
  have hC := one_le_interpolationRemainderConstant_two
  have hQ : 4 / b ≤ retainedTrajScaleQ J b ℓ := by
    unfold retainedTrajScaleQ
    have := p.J_real; have := p.loss
    have : 2 * 1 * 2 ≤ 2 * (J : ℝ) * ℓ := by nlinarith
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have hQ0 := p.Q_nonneg
  have hbig : (59000000 : ℝ) ≤ b ^ 5 := by
    have := p.b_big
    have : b ≤ b ^ 5 := le_self_pow₀ p.one_le_b (by norm_num)
    linarith
  have h1 : 3584 * (1440 * h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2 =
      7431782400 * (h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2 := by ring
  rw [h1]
  have h2 : 7431782400 * (1 / b ^ 3) ^ 2 ≤ 128 / b := by
    have : 7431782400 * (1 / b ^ 3) ^ 2 = 7431782400 / b ^ 6 := by
      rw [div_pow]; ring
    rw [this, div_le_div_iff₀ (pow_pos hb 6) hb]
    have : b ^ 6 = b * b ^ 5 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hbig hb.le]
  calc 7431782400 * (h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2
      ≤ 7431782400 * (1 / b ^ 3) ^ 2 := by gcongr
    _ ≤ 128 / b := h2
    _ = 32 * (4 / b) := by ring
    _ ≤ 32 * retainedTrajScaleQ J b ℓ := by gcongr
    _ ≤ 32 * interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ := by nlinarith

/-- The remainder `M' = 32 C(2) (∑ Re σ) Jkl + 3584 ε²` of `positiveTrajectory_hull_control`, with
`∑ Re σ ≤ 1/2` (real times: `≤ 1/3`; complex: `< 1/2`) and `Jkl ≤ Q`, is at most `64 C(2) Q`. -/
theorem hullM_le : 32 * interpolationRemainderConstant 2 * (1 / 2) * retainedTrajScaleQ J b ℓ +
    3584 * (1440 * h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) ^ 2 ≤
    64 * interpolationRemainderConstant 2 * retainedTrajScaleQ J b ℓ := by
  have h1 := p.epsilon_sq_guard
  have hC := one_le_interpolationRemainderConstant_two
  have hQ := p.Q_nonneg
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ interpolationRemainderConstant 2) hQ]


/-! ### Jacobian guards (`hL_h ≪ 1`, `|D_zΔ|_F ≲ hL_h`) -/

theorem div_le_of_mono {M : ℝ} {k : ℕ} (hk : 1 ≤ k) (hM : 1000000000000 * M ≤ b) :
    M / b ^ k ≤ 1 / 1000000000000 := by
  have hb := p.b_pos
  rw [div_le_iff₀ (pow_pos hb k)]
  have h1 : b ≤ b ^ k := le_self_pow₀ p.one_le_b (by omega)
  linarith

theorem hLhull_le : h * retainedTrajScaleHullCov ℓ L ≤ 1 / b ^ 3 := by
  have hb := p.b_pos
  have hloss := p.loss_le
  have hprod := p.product
  unfold retainedTrajScaleHullCov
  have : h * (632 * (ℓ * L)) = 632 * ℓ * (h * L) := by ring
  rw [this, p.inv_pow_four_eq]
  calc 632 * ℓ * (h * L) ≤ 632 * ℓ * (1 / b ^ 4) := by
        have : 0 ≤ 632 * ℓ := by have := p.loss; positivity
        exact mul_le_mul_of_nonneg_left hprod this
    _ ≤ b * (1 / b ^ 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

theorem Kop_le : retainedTrajScaleKop J h ≤ 18 * (J : ℝ) ^ 2 := by
  rw [retainedTrajScaleKop_eq]
  have h1 := p.Lam_sq_le
  have h2 := p.exp_h_le_two
  have h0 : 0 ≤ retainedTrajScaleLam J ^ 2 := sq_nonneg _
  calc retainedTrajScaleLam J ^ 2 * Real.exp h ≤ (9 * (J : ℝ) ^ 2) * 2 :=
        mul_le_mul h1 h2 (Real.exp_pos h).le (by positivity)
    _ = _ := by ring

omit p in
theorem Kop_nonneg : 0 ≤ retainedTrajScaleKop J h := by
  rw [retainedTrajScaleKop_eq]
  have := Real.exp_pos h
  positivity

/-- `κ = Λ² e^h · h · L_hull ≤ 1/b³` (`hL_h ≪_log 1` with explicit `𝔏₂`-power; contraction factor of
`norm_retainedJacobian_sub_one_le`). -/
theorem kappa_le : retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L ≤ 1 / b ^ 3 := by
  have hb := p.b_pos
  have hmono := p.mono_le 0 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at hmono
  have hprod := p.product
  have hK := p.Kop_le
  unfold retainedTrajScaleHullCov
  have e : retainedTrajScaleKop J h * h * (632 * (ℓ * L)) =
      632 * retainedTrajScaleKop J h * ℓ * (h * L) := by ring
  rw [e, p.inv_pow_four_eq]
  have hl := p.loss
  calc 632 * retainedTrajScaleKop J h * ℓ * (h * L)
      ≤ 632 * (18 * (J : ℝ) ^ 2) * ℓ * (1 / b ^ 4) := by
        have : 0 ≤ retainedTrajScaleKop J h := Kop_nonneg
        have hhL0 : 0 ≤ h * L := mul_nonneg p.step_pos.le p.L_pos.le
        gcongr
    _ = 11376 * (ℓ * (J : ℝ) ^ 2) * (1 / b ^ 4) := by ring
    _ ≤ b * (1 / b ^ 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

theorem kappa_le_sixteenth : retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L ≤ 1 / 16 := by
  refine p.kappa_le.trans ?_
  have hbig : (16 : ℝ) ≤ b ^ 3 := by
    have := p.b_big
    have : b ≤ b ^ 3 := le_self_pow₀ p.one_le_b (by norm_num)
    linarith
  exact one_div_le_one_div_of_le (by norm_num) hbig

theorem inv_cube_le : 1 / b ^ 3 ≤ 1 / 117964800 := by
  have hbig : (117964800 : ℝ) ≤ b ^ 3 := by
    have := p.b_big
    have : b ≤ b ^ 3 := le_self_pow₀ p.one_le_b (by norm_num)
    linarith
  exact one_div_le_one_div_of_le (by norm_num) hbig

theorem kappa_nonneg : 0 ≤ retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L := by
  have : 0 ≤ retainedTrajScaleKop J h := Kop_nonneg
  have := p.step_pos
  have : 0 ≤ retainedTrajScaleHullCov ℓ L := by
    unfold retainedTrajScaleHullCov; have := p.ellL_pos; positivity
  positivity

/-- The operator-norm deviation of the iterates is at most `1/3`. -/
theorem opDev_le : retainedTrajScaleOpDev J h ℓ L ≤ 1 / 3 := by
  have hκ := p.kappa_le
  have hκ0 := p.kappa_nonneg
  have hhL := p.hLhull_le
  have hb3 := p.inv_cube_le
  have hexp := p.exp_h_sub_one_le
  have he2 := p.exp_h_le_two
  have hLh0 : 0 ≤ retainedTrajScaleHullCov ℓ L := by
    unfold retainedTrajScaleHullCov; have := p.ellL_pos; positivity
  unfold retainedTrajScaleOpDev
  have hden : 1 / 2 ≤ 1 - retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L := by
    linarith
  rw [div_le_iff₀ (by linarith)]
  have hn1 : (Real.exp h - 1) * retainedTrajScaleHullCov ℓ L ≤ 2 * (h * retainedTrajScaleHullCov ℓ L) := by
    have : 0 ≤ retainedTrajScaleHullCov ℓ L := hLh0
    nlinarith
  have hn2 : retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L * (1 + Real.exp h) ≤
      3 * (retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L) := by
    nlinarith
  nlinarith

theorem frobDev_le : retainedTrajScaleFrobDev J h ℓ L ≤ 1 / 4 := by
  have hκ := p.kappa_le
  have hκ0 := p.kappa_nonneg
  have hb3 := p.inv_cube_le
  have hop := p.opDev_le
  have he2 := p.exp_h_le_two
  unfold retainedTrajScaleFrobDev
  have hOp0 : 0 ≤ retainedTrajScaleOpDev J h ℓ L := by
    unfold retainedTrajScaleOpDev
    have hLh0 : 0 ≤ retainedTrajScaleHullCov ℓ L := by
      unfold retainedTrajScaleHullCov; have := p.ellL_pos; positivity
    have : 0 ≤ retainedTrajScaleKop J h := Kop_nonneg; have := p.step_pos
    have h1 : 0 ≤ Real.exp h - 1 := by linarith [Real.one_le_exp p.step_pos.le]
    apply div_nonneg
    · positivity
    · linarith
  have hfac : 1 + retainedTrajScaleOpDev J h ℓ L + Real.exp h ≤ 10 / 3 := by linarith
  calc retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L *
        (1 + retainedTrajScaleOpDev J h ℓ L + Real.exp h)
      ≤ (retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L) * (10 / 3) :=
        mul_le_mul_of_nonneg_left hfac hκ0
    _ ≤ (1 / 117964800) * (10 / 3) := by nlinarith
    _ ≤ 1 / 4 := by norm_num

omit p in
theorem candJac_eq : retainedTrajScaleCandJac J h ℓ L =
    (10 / 3) * (retainedTrajScaleKop J h * h * retainedTrajScaleHullCov ℓ L) := by
  unfold retainedTrajScaleCandJac; ring

theorem candJac_le : retainedTrajScaleCandJac J h ℓ L ≤ 1 / 4 := by
  rw [candJac_eq]
  have := p.kappa_le
  have := p.inv_cube_le
  nlinarith

theorem candJac_nonneg : 0 ≤ retainedTrajScaleCandJac J h ℓ L := by
  rw [candJac_eq]
  have := p.kappa_nonneg
  positivity

/-- `|D_zΔ|_F ≤ 6h · 2C_* e^{c_ρ} J Λ (10/3) L_hull ≤ 1/b³` at an auxiliary point. -/
theorem auxJac_le : retainedTrajScaleAuxJac J h ℓ L Cs cρ ≤ 1 / b ^ 3 := by
  have hb := p.b_pos
  have hmono := p.mono_le 0 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at hmono
  have hprod := p.product
  have hΛ := p.Lam_bounds
  have hS := p.S_ge
  have hl := p.loss
  have hJ := p.J_pos
  set S := Cs * Real.exp cρ with hSdef
  have e : retainedTrajScaleAuxJac J h ℓ L Cs cρ =
      40 * S * J * retainedTrajScaleLam J * (632 * ℓ) * (h * L) := by
    unfold retainedTrajScaleAuxJac retainedTrajScaleHullCov; ring
  rw [e, p.inv_pow_four_eq]
  have hΛ0 : 0 ≤ retainedTrajScaleLam J := by linarith
  calc 40 * S * J * retainedTrajScaleLam J * (632 * ℓ) * (h * L)
      ≤ 40 * S * J * (3 * J) * (632 * ℓ) * (1 / b ^ 4) := by
        have : 0 ≤ 40 * S * (J : ℝ) := by positivity
        have hhL0 : 0 ≤ h * L := mul_nonneg p.step_pos.le p.L_pos.le
        have hΛ2 : retainedTrajScaleLam J ≤ 3 * J := hΛ.2
        gcongr
    _ = 75840 * (S * ℓ * (J : ℝ) ^ 2) * (1 / b ^ 4) := by ring
    _ ≤ b * (1 / b ^ 4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

theorem auxJac_nonneg : 0 ≤ retainedTrajScaleAuxJac J h ℓ L Cs cρ := by
  have hΛ0 : 0 ≤ retainedTrajScaleLam J := by linarith [p.Lam_bounds.1]
  have hS : 0 ≤ Cs * Real.exp cρ := by linarith [p.S_ge]
  have hh := p.step_pos
  have hJ := p.J_pos
  have : 0 ≤ retainedTrajScaleHullCov ℓ L := by
    unfold retainedTrajScaleHullCov; have := p.ellL_pos; positivity
  unfold retainedTrajScaleAuxJac
  positivity

/-- The candidate displacement `Λ² e^h h Node` and Jacobian are dominated by the auxiliary ones,
so the single pair `(δ, AuxJac)` covers candidate values, auxiliary points and equal-time segments. -/
theorem cand_disp_le_delta : retainedTrajScaleKop J h * h * retainedTrajScaleNode J b ℓ L ≤
    retainedTrajScaleDelta J b ℓ h L Cs cρ := by
  have hΛ := p.Lam_bounds
  have hS := p.S_ge
  have hJ := p.J_real
  have hh := p.step_pos
  have hn : 0 ≤ retainedTrajScaleNode J b ℓ L := node_nonneg
  rw [delta_eq, retainedTrajScaleKop_eq]
  have he := p.exp_h_le_two
  have hΛ0 : 0 ≤ retainedTrajScaleLam J := by linarith
  have h1 : retainedTrajScaleLam J ^ 2 * Real.exp h ≤ 12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J := by
    have : retainedTrajScaleLam J ^ 2 * Real.exp h ≤ retainedTrajScaleLam J * (3 * J) * 2 := by
      calc retainedTrajScaleLam J ^ 2 * Real.exp h =
            retainedTrajScaleLam J * retainedTrajScaleLam J * Real.exp h := by ring
        _ ≤ retainedTrajScaleLam J * (3 * J) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΛ.2 hΛ0) he (Real.exp_pos h).le (by positivity)
    nlinarith [mul_nonneg hΛ0 (by linarith : (0:ℝ) ≤ J)]
  calc retainedTrajScaleLam J ^ 2 * Real.exp h * h * retainedTrajScaleNode J b ℓ L
      = (retainedTrajScaleLam J ^ 2 * Real.exp h) * (h * retainedTrajScaleNode J b ℓ L) := by ring
    _ ≤ (12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J) * (h * retainedTrajScaleNode J b ℓ L) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-! ### Loewner constant and the four-term density remainder -/

/-- The Loewner constant of `β_gβ_gᵀ ⪯ Loewner · C_s` (the manuscript's `𝔏₁^C/𝔏₂`) is at most `1`. -/
theorem loewner_le_one : retainedTrajScaleLoewner J b ℓ Cs cρ ≤ 1 := by
  have hb := p.b_pos
  have hmono := p.mono_le 1 2 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_one] at hmono
  have hΛ := p.Lam_sq_le
  unfold retainedTrajScaleLoewner
  rw [div_le_one hb]
  set S := Cs * Real.exp cρ
  have hC : 0 ≤ interpolationRemainderConstant 2 := by
    linarith [one_le_interpolationRemainderConstant_two]
  calc 2048 * interpolationRemainderConstant 2 * S ^ 2 * (J : ℝ) ^ 3 * retainedTrajScaleLam J ^ 2 * ℓ
      ≤ 2048 * interpolationRemainderConstant 2 * S ^ 2 * (J : ℝ) ^ 3 * (9 * (J : ℝ) ^ 2) * ℓ := by
        have := p.J_pos; have := p.loss
        gcongr
    _ = 18432 * (interpolationRemainderConstant 2 * S ^ 2 * (J : ℝ) ^ 5 * ℓ) := by ring
    _ ≤ b := by nlinarith

theorem loewner_nonneg : 0 ≤ retainedTrajScaleLoewner J b ℓ Cs cρ := by
  unfold retainedTrajScaleLoewner
  have hb := p.b_pos
  have hC : 0 ≤ interpolationRemainderConstant 2 := by
    linarith [one_le_interpolationRemainderConstant_two]
  have := p.J_pos; have := p.loss
  have : 0 ≤ retainedTrajScaleLam J ^ 2 := sq_nonneg _
  positivity

/-- **Density remainder** (`eq:query-density`, the four terms
`4(τ² tr C_s + τ² |C_s|_F² + |Δ|² + |D_zΔ|_F²)` of `lem:perturbed-euler-density`):
with `tr C_s ≤ 80 Dbar` (exponent `1/80` of the common-centre bound), `|C_s|_F ≤ ℓ L`, `|Δ| ≤ δ` and
`|D_zΔ|_F ≤ AuxJac`, the remainder is at most `1/2` for every `0 ≤ τ ≤ 3h`
(auxiliary points at `τ = 3h`; candidate values `τ ≤ h`, with `|Δ| ≤ δ` and `|D_zΔ|_F ≤ AuxJac`
by `cand_disp_le_delta`, `candJac_le_auxJac`). -/
theorem density_remainder_le {τ : ℝ} (hτ : 0 ≤ τ) (hτh : τ ≤ 3 * h) :
    4 * (τ ^ 2 * (80 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ + (ℓ * L) ^ 2) +
      retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 +
      retainedTrajScaleAuxJac J h ℓ L Cs cρ ^ 2) ≤ 1 / 2 := by
  have hb := p.b_pos
  have hD := p.h2Dbar_le
  have hD0 : 0 ≤ h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ := by
    have := p.Dbar_nonneg; positivity
  have hδ := p.delta_sq_le
  have hA := p.auxJac_le
  have hA0 := p.auxJac_nonneg
  have hz := p.inv_cube_le
  have hloss := p.loss_le
  have hprod := p.product
  have hτ2 : τ ^ 2 ≤ 9 * h ^ 2 := by nlinarith
  have hDbar0 := p.Dbar_nonneg
  have hhl : h * (ℓ * L) ≤ 1 / b ^ 3 := by
    have : h * (ℓ * L) = ℓ * (h * L) := by ring
    rw [this, p.inv_pow_four_eq]
    calc ℓ * (h * L) ≤ ℓ * (1 / b ^ 4) := mul_le_mul_of_nonneg_left hprod (by linarith [p.loss])
      _ ≤ b * (1 / b ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hhl0 : 0 ≤ h * (ℓ * L) := by have := p.ellL_pos; have := p.step_pos; positivity
  have hsq1 : (h * (ℓ * L)) ^ 2 ≤ (1 / b ^ 3) ^ 2 := pow_le_pow_left₀ hhl0 hhl 2
  have hsq2 : retainedTrajScaleAuxJac J h ℓ L Cs cρ ^ 2 ≤ (1 / b ^ 3) ^ 2 :=
    pow_le_pow_left₀ hA0 hA 2
  have hu0 : 0 ≤ 1 / b ^ 3 := by positivity
  have hu2 : (1 / b ^ 3) ^ 2 ≤ 1 / b ^ 3 * (1 / 117964800) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hz hu0
  have hmain : τ ^ 2 * (80 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ + (ℓ * L) ^ 2) ≤
      720 * (h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) + 9 * (h * (ℓ * L)) ^ 2 := by
    have h0 : 0 ≤ 80 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ + (ℓ * L) ^ 2 := by positivity
    calc τ ^ 2 * (80 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ + (ℓ * L) ^ 2)
        ≤ (9 * h ^ 2) * (80 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ + (ℓ * L) ^ 2) :=
          mul_le_mul_of_nonneg_right hτ2 h0
      _ = _ := by ring
  have hu : 1 / b ^ 3 ≤ 1 / 117964800 := hz
  nlinarith


theorem hullCov_nonneg : 0 ≤ retainedTrajScaleHullCov ℓ L := by
  unfold retainedTrajScaleHullCov; have := p.ellL_pos; positivity

theorem opDev_nonneg : 0 ≤ retainedTrajScaleOpDev J h ℓ L := by
  have hκ := p.kappa_le
  have hb3 := p.inv_cube_le
  unfold retainedTrajScaleOpDev
  have hLh0 := p.hullCov_nonneg
  have h1 : 0 ≤ Real.exp h - 1 := by linarith [Real.one_le_exp p.step_pos.le]
  have : 0 ≤ retainedTrajScaleKop J h := Kop_nonneg
  have := p.step_pos
  apply div_nonneg
  · positivity
  · linarith

theorem frobDev_nonneg : 0 ≤ retainedTrajScaleFrobDev J h ℓ L := by
  have := p.kappa_nonneg
  have := p.opDev_nonneg
  have := Real.exp_pos h
  unfold retainedTrajScaleFrobDev
  positivity

/-- The candidate Jacobian bound is dominated by the auxiliary one. -/
theorem candJac_le_auxJac : retainedTrajScaleCandJac J h ℓ L ≤ retainedTrajScaleAuxJac J h ℓ L Cs cρ := by
  have hΛ := p.Lam_bounds
  have hS := p.S_ge
  have hJ := p.J_real
  have hh := p.step_pos
  have he := p.exp_h_le_two
  have hLh0 := p.hullCov_nonneg
  have hΛ0 : 0 ≤ retainedTrajScaleLam J := by linarith
  have h1 : retainedTrajScaleKop J h ≤ 12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J := by
    rw [retainedTrajScaleKop_eq]
    have : retainedTrajScaleLam J ^ 2 * Real.exp h ≤ retainedTrajScaleLam J * (3 * J) * 2 := by
      calc retainedTrajScaleLam J ^ 2 * Real.exp h =
            retainedTrajScaleLam J * retainedTrajScaleLam J * Real.exp h := by ring
        _ ≤ retainedTrajScaleLam J * (3 * J) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΛ.2 hΛ0) he (Real.exp_pos h).le (by positivity)
    nlinarith [mul_nonneg hΛ0 (by linarith : (0:ℝ) ≤ J)]
  unfold retainedTrajScaleCandJac retainedTrajScaleAuxJac
  calc retainedTrajScaleKop J h * h * ((10 / 3) * retainedTrajScaleHullCov ℓ L)
      ≤ (12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J) * h *
        ((10 / 3) * retainedTrajScaleHullCov ℓ L) := by gcongr
    _ = _ := by ring

/-- **`|r_s·Δ − tr D_zΔ| ≲ 𝔏₂⁻¹`** at an auxiliary point: the explicit trace combination bound
`TraceDisp = 6h · 2C_*e^{c_ρ} J Λ · Trace` (`retainedTrajScaleTrace`) is at most `1/16`.  At a
candidate value `Δ = 𝒰ζ` the bound is `Λ²e^h h · Trace ≤ TraceDisp` (`Kop_le` / `cand_disp_le_delta`). -/
theorem traceDisp_le : retainedTrajScaleTraceDisp J b d1 h L ℓ Cs cρ ≤ 1 / 16 := by
  have hb := p.b_pos
  have hh := p.step_pos
  have hℓ := p.loss
  have hJ := p.J_real
  have hS := p.S_ge
  have hC := one_le_interpolationRemainderConstant_two
  have hC0 : 0 ≤ interpolationRemainderConstant 2 := by linarith
  have hΛ := p.Lam_bounds
  have hDb := p.h2Dbar_le
  have hF := p.frobDev_le
  have hF0 := p.frobDev_nonneg
  have hLh := p.hLhull_le
  have hLh0 : 0 ≤ h * retainedTrajScaleHullCov ℓ L := mul_nonneg hh.le p.hullCov_nonneg
  have hKop := p.Kop_le
  have hKop0 : 0 ≤ retainedTrajScaleKop J h := Kop_nonneg
  have hnode := p.node_sq_eq
  have hprod := p.product
  have hz := p.inv_cube_le
  have hDbar0 := p.Dbar_nonneg
  have hS0 : 0 ≤ Cs * Real.exp cρ := by linarith
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have hΛ0 : 0 ≤ retainedTrajScaleLam J := by linarith [hΛ.1]
  -- X = h Node²
  have hX0 : 0 ≤ h * retainedTrajScaleNode J b ℓ L ^ 2 := by positivity
  have hX : h * retainedTrajScaleNode J b ℓ L ^ 2 ≤
      512 * interpolationRemainderConstant 2 * (J : ℝ) * ℓ ^ 2 * (1 / b ^ 5) := by
    rw [hnode]
    have e : h * (512 * interpolationRemainderConstant 2 * (J : ℝ) * ℓ ^ 2 * L / b) =
        512 * interpolationRemainderConstant 2 * (J : ℝ) * ℓ ^ 2 * (h * L) / b := by ring
    rw [e]
    have hhL0 : 0 ≤ h * L := mul_nonneg hh.le p.L_pos.le
    calc 512 * interpolationRemainderConstant 2 * (J : ℝ) * ℓ ^ 2 * (h * L) / b
        ≤ 512 * interpolationRemainderConstant 2 * (J : ℝ) * ℓ ^ 2 * (1 / b ^ 4) / b := by gcongr
      _ = _ := by field_simp
  have hT : h * retainedTrajScaleTrace J b d1 h L ℓ Cs cρ =
      2 * ℓ * retainedTrajScaleQ J b ℓ + h * retainedTrajScaleNode J b ℓ L ^ 2 +
        2 * retainedTrajScaleKop J h * (h * retainedTrajScaleNode J b ℓ L ^ 2) +
        1000 * (h ^ 2 * retainedTrajScaleDbar J b d1 h L ℓ Cs cρ) +
        (h * retainedTrajScaleHullCov ℓ L) *
          (2 * (h * retainedTrajScaleHullCov ℓ L) + retainedTrajScaleFrobDev J h ℓ L) := by
    unfold retainedTrajScaleTrace
    field_simp
  have hu0 : 0 ≤ 1 / b ^ 3 := by positivity
  have hlast : (h * retainedTrajScaleHullCov ℓ L) *
      (2 * (h * retainedTrajScaleHullCov ℓ L) + retainedTrajScaleFrobDev J h ℓ L) ≤ 1 / b ^ 3 := by
    have h2 : 2 * (h * retainedTrajScaleHullCov ℓ L) + retainedTrajScaleFrobDev J h ℓ L ≤ 1 := by
      linarith
    have h3 : 0 ≤ 2 * (h * retainedTrajScaleHullCov ℓ L) + retainedTrajScaleFrobDev J h ℓ L := by
      linarith
    calc _ ≤ (1 / b ^ 3) * 1 := mul_le_mul hLh h2 h3 hu0
      _ = _ := by ring
  have hKX : 2 * retainedTrajScaleKop J h * (h * retainedTrajScaleNode J b ℓ L ^ 2) ≤
      36 * (J : ℝ) ^ 2 * (h * retainedTrajScaleNode J b ℓ L ^ 2) := by
    nlinarith
  set X := h * retainedTrajScaleNode J b ℓ L ^ 2 with hXdef
  have hTb : h * retainedTrajScaleTrace J b d1 h L ℓ Cs cρ ≤
      2 * ℓ * retainedTrajScaleQ J b ℓ + (1 + 36 * (J : ℝ) ^ 2) * (512 * interpolationRemainderConstant 2 * (J : ℝ) * ℓ ^ 2 *
        (1 / b ^ 5)) + 1000 * (1 / b ^ 3) + 1 / b ^ 3 := by
    rw [hT]
    have : (1 + 36 * (J : ℝ) ^ 2) * X ≤ (1 + 36 * (J : ℝ) ^ 2) * (512 * interpolationRemainderConstant 2 *
        (J : ℝ) * ℓ ^ 2 * (1 / b ^ 5)) := mul_le_mul_of_nonneg_left hX (by positivity)
    nlinarith
  have hTr : retainedTrajScaleTraceDisp J b d1 h L ℓ Cs cρ =
      12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J *
        (h * retainedTrajScaleTrace J b d1 h L ℓ Cs cρ) := by
    unfold retainedTrajScaleTraceDisp; ring
  have hmono1 := p.mono_le 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmono2 := p.mono_le 1 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmono3 := p.mono_le 1 1 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmono4 := p.mono_le 0 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul, pow_one, mul_one] at hmono1 hmono2 hmono3 hmono4
  have hd1 := p.div_le_of_mono (M := Cs * Real.exp cρ * ℓ ^ 2 * (J : ℝ) ^ 3) (k := 1) le_rfl hmono1
  have hd2 := p.div_le_of_mono (M := interpolationRemainderConstant 2 * (Cs * Real.exp cρ) * ℓ ^ 2 *
    (J : ℝ) ^ 3) (k := 5) (by norm_num) hmono2
  have hd3 := p.div_le_of_mono (M := interpolationRemainderConstant 2 * (Cs * Real.exp cρ) * ℓ ^ 2 *
    (J : ℝ) ^ 5) (k := 5) (by norm_num) hmono3
  have hd4 := p.div_le_of_mono (M := Cs * Real.exp cρ * (J : ℝ) ^ 2) (k := 3) (by norm_num) hmono4
  rw [hTr]
  have hQ0 := p.Q_nonneg
  have hTb0 : 0 ≤ 2 * ℓ * retainedTrajScaleQ J b ℓ + (1 + 36 * (J : ℝ) ^ 2) * (512 * interpolationRemainderConstant 2 *
      (J : ℝ) * ℓ ^ 2 * (1 / b ^ 5)) + 1000 * (1 / b ^ 3) + 1 / b ^ 3 := by positivity
  have hcoef0 : 0 ≤ 12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J := by positivity
  calc 12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J *
        (h * retainedTrajScaleTrace J b d1 h L ℓ Cs cρ)
      ≤ (12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J) *
        (2 * ℓ * retainedTrajScaleQ J b ℓ + (1 + 36 * (J : ℝ) ^ 2) * (512 * interpolationRemainderConstant 2 * (J : ℝ) *
          ℓ ^ 2 * (1 / b ^ 5)) + 1000 * (1 / b ^ 3) + 1 / b ^ 3) :=
        mul_le_mul_of_nonneg_left hTb hcoef0
    _ ≤ (36 * (Cs * Real.exp cρ) * (J : ℝ) ^ 2) *
        (2 * ℓ * retainedTrajScaleQ J b ℓ + (1 + 36 * (J : ℝ) ^ 2) * (512 * interpolationRemainderConstant 2 * (J : ℝ) *
          ℓ ^ 2 * (1 / b ^ 5)) + 1000 * (1 / b ^ 3) + 1 / b ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ hTb0
        have : 12 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J ≤
            12 * (Cs * Real.exp cρ) * J * (3 * J) := by
          apply mul_le_mul_of_nonneg_left hΛ.2 (by positivity)
        nlinarith
    _ = 144 * ((Cs * Real.exp cρ * ℓ ^ 2 * (J : ℝ) ^ 3) / b ^ 1) +
        18432 * ((interpolationRemainderConstant 2 * (Cs * Real.exp cρ) * ℓ ^ 2 * (J : ℝ) ^ 3) / b ^ 5) +
        663552 * ((interpolationRemainderConstant 2 * (Cs * Real.exp cρ) * ℓ ^ 2 * (J : ℝ) ^ 5) / b ^ 5) +
        36036 * ((Cs * Real.exp cρ * (J : ℝ) ^ 2) / b ^ 3) := by
        unfold retainedTrajScaleQ
        field_simp
        ring
    _ ≤ 1 / 16 := by
        have : 144 * ((Cs * Real.exp cρ * ℓ ^ 2 * (J : ℝ) ^ 3) / b ^ 1) +
            18432 * ((interpolationRemainderConstant 2 * (Cs * Real.exp cρ) * ℓ ^ 2 *
              (J : ℝ) ^ 3) / b ^ 5) +
            663552 * ((interpolationRemainderConstant 2 * (Cs * Real.exp cρ) * ℓ ^ 2 *
              (J : ℝ) ^ 5) / b ^ 5) +
            36036 * ((Cs * Real.exp cρ * (J : ℝ) ^ 2) / b ^ 3) ≤
            144 * (1 / 1000000000000) + 18432 * (1 / 1000000000000) + 663552 * (1 / 1000000000000) +
              36036 * (1 / 1000000000000) := by gcongr
        refine this.trans ?_
        norm_num


/-! ### The manuscript's `≲_log` scalings as explicit identities

`|ζ|² ≲ L_h/𝔏₂`, `|β_g|² ≲ L_h/𝔏₂`, `|Δ|² ≲ h²L_h/𝔏₂`, `|D_zΔ|_F ≲ hL_h`, each with the explicit loss
(a polynomial in `J, Λ, ℓ, C_*e^{c_ρ}`) in place of `≲_log`. -/

theorem coeff_sq_eq : retainedTrajScaleCoeff J b ℓ L Cs cρ ^ 2 =
    (2048 * interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2 * (J : ℝ) ^ 3 *
      retainedTrajScaleLam J ^ 2 * ℓ ^ 2) * (L / b) := by
  have h1 : retainedTrajScaleCoeff J b ℓ L Cs cρ ^ 2 =
      (2 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J) ^ 2 *
        retainedTrajScaleNode J b ℓ L ^ 2 := by
    unfold retainedTrajScaleCoeff; ring
  rw [h1, p.node_sq_eq]
  have := p.b_pos
  field_simp
  ring

theorem delta_sq_eq : retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 =
    (73728 * interpolationRemainderConstant 2 * (Cs * Real.exp cρ) ^ 2 * (J : ℝ) ^ 3 *
      retainedTrajScaleLam J ^ 2 * ℓ ^ 2) * (h ^ 2 * L / b) := by
  have h1 : retainedTrajScaleDelta J b ℓ h L Cs cρ ^ 2 =
      36 * h ^ 2 * retainedTrajScaleCoeff J b ℓ L Cs cρ ^ 2 := by
    unfold retainedTrajScaleDelta; ring
  rw [h1, p.coeff_sq_eq]
  have := p.b_pos
  field_simp
  ring

omit p in
theorem auxJac_eq : retainedTrajScaleAuxJac J h ℓ L Cs cρ =
    (40 * (Cs * Real.exp cρ) * J * retainedTrajScaleLam J * (632 * ℓ)) * (h * L) := by
  unfold retainedTrajScaleAuxJac retainedTrajScaleHullCov
  ring

end RetainedTrajectoryScale
end SqrtDiffusion.Parameters
