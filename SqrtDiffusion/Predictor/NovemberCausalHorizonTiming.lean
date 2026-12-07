import SqrtDiffusion.Predictor.NovemberCausalPhysical
import SqrtDiffusion.Predictor.NovemberCausalQueries

/-! Timing for the proposed full-horizon predictor with a contracted guide.
Only timing is proved here. The pinned manuscript implementation and
analytic accuracy assumptions are not changed. -/

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

theorem elapsedTime_last_paid_gap {h : ℝ} {m J : ℕ}
    (hm : 0 < m) (hJ : 0 < J) :
    elapsedTime h m J (((J+1)*m)-1) = h - h/(2*(m : ℝ)) := by
  let i := ((J+1)*m)-1
  have hi : i = J*m+(m-1) := by dsimp [i]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hdiv : i/m = J := by
    rw [hi, Nat.mul_comm J m, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
  have hsucc : i+1 = (J+1)*m := by
    exact Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < J+1) hm)
  have hstep := elapsedTime_step (H := h) J i hm
  rw [hsucc, elapsedTime_terminal h J hm, hdiv] at hstep
  have hpow : (2 : ℝ)^J = (2 : ℝ)^(J-1)*2 := by
    conv_lhs => rw [show J = (J-1)+1 by omega, pow_succ]
  have hh : timeUnit h m J * blockScale J = h/(2*(m : ℝ)) := by
    unfold timeUnit blockScale
    rw [hpow]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp [hmR]
  rw [hh] at hstep
  change elapsedTime h m J i = _
  linarith

theorem nodeQuery_shift_le_half {a : ℝ} (ha : 0 ≤ a) :
    Real.log (nodeQueryScale a) ≤ a/2 := by
  rw [nodeQueryScale, Real.log_sqrt (by linarith)]
  have hr := Real.log_le_sub_one_of_pos (x := 1+a) (by linarith)
  linarith

theorem fullHorizon_query_le_step_end {h η c : ℝ} (hh : 0 < h)
    (hη : 0 ≤ η) {m J i : ℕ} (hm : 0 < m) (hJ : 0 < J)
    (hc : 0 ≤ c) (hmargin : c*η*(m : ℝ) ≤ 1) (hi : i < (J+1)*m)
    (s : ℝ) :
    nodeQueryTime s (elapsedTime h m J i) (c*η*h) ≤ s+h := by
  have hmono := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh hm J)
  have hg := hmono.monotone (show i ≤ ((J+1)*m)-1 by omega)
  rw [elapsedTime_last_paid_gap hm hJ] at hg
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hshift := nodeQuery_shift_le_half (mul_nonneg (mul_nonneg hc hη) hh.le)
  have hfit : c*η*h/2 ≤ h/(2*(m : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(m : ℝ))).mpr
    calc
      (c*η*h/2)*(2*(m : ℝ)) = (c*η*(m : ℝ))*h := by ring
      _ ≤ h := by simpa using mul_le_mul_of_nonneg_right hmargin hh.le
  unfold nodeQueryTime
  linarith

/-- A single query-tilt constant works for the whole range once the mesh cell
count per block is bounded by a constant times the squared log. -/
theorem eta_mul_log_mesh_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    η*(1-Real.log η)^2 ≤ 6 := by
  let t := -Real.log η
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hη.le hη1)
  have he : 1 ≤ Real.exp t := by simpa using Real.exp_le_exp.mpr ht
  have hp : t^2/2 ≤ Real.exp t := by
    simpa using Real.pow_div_factorial_le_exp t ht 2
  have hsq : (1+t)^2 ≤ 6*Real.exp t := by
    nlinarith [sq_nonneg (t-1)]
  have hmul := mul_le_mul_of_nonneg_left hsq hη.le
  have heq : Real.exp t = η⁻¹ := by simp [t, Real.exp_neg, Real.exp_log hη]
  rw [heq, ← mul_assoc, mul_comm η 6, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one] at hmul
  exact hmul

theorem fullHorizon_uniform_tilt_margin {η c M : ℝ} {m : ℕ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hm : (m : ℝ) ≤ M*(1-Real.log η)^2) (hconst : 6*c*M ≤ 1) :
    c*η*(m : ℝ) ≤ 1 := by
  calc
    c*η*(m : ℝ) ≤ c*η*(M*(1-Real.log η)^2) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg hc hη.le)
    _ = (c*M)*(η*(1-Real.log η)^2) := by ring
    _ ≤ (c*M)*6 :=
      mul_le_mul_of_nonneg_left (eta_mul_log_mesh_bound hη hη1) (mul_nonneg hc hM)
    _ ≤ 1 := by linarith

theorem fullHorizon_guide_time_mem {h η τ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hτ : τ ∈ Set.Icc 0 h) :
    (1-η)*τ ∈ Set.Icc 0 h := by
  refine ⟨mul_nonneg (sub_nonneg.mpr hη1) hτ.1, ?_⟩
  linarith [mul_nonneg hη0 hτ.1, hτ.2]

end SqrtDiffusion.Predictor.NovemberCausal
