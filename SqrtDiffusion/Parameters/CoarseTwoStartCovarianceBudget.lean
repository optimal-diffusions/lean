import SqrtDiffusion.Parameters.CoarseTwoStartOffsetBudget

/-! # The unchanged source scale pays the absolute-only covariance cutoff
Arithmetic adapted with attribution from the independently compiled
coarse-two-start-covariance-statement-independent-20261015/ScalarFeasibility.lean,
SHA256 7747510a043df9019fe4f2fef6b848ddbaddb7498f274141ccc7ba5262892dab. -/
noncomputable section
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ}

theorem two_start_covariance_logarithm_bound (hb : 1 < b) : Real.log (2560*b^2) ≤ 2562*b := by
  have hp : 0 < b := by linarith
  rw [Real.log_mul (by norm_num : (2560:ℝ) ≠ 0) (pow_ne_zero 2 hp.ne'),
    Real.log_pow]
  have hc := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2560)
  have hl := Real.log_le_sub_one_of_pos hp
  norm_num only [Nat.cast_ofNat] at *
  nlinarith

theorem two_start_covariance_source_guard (p : CoarseTrajectoryScale J b d1 h L Cstar) :
    64*(34*h^2)*(coarseTwoStartOffsetBudget J d1 + Real.log (2560*b^2)) ≤ 1/160 := by
  have hb := p.b_pos
  have hj := p.J_cube
  have hb45 : b^4 ≤ b^5 := pow_le_pow_right₀ p.large.le (by decide)
  have hD : h^2*coarseTwoStartOffsetBudget J d1 ≤ 2048*(J:ℝ)^3/b^4 := by
    calc _ = (2048*(J:ℝ)^3)*(h^2*d1) := by unfold coarseTwoStartOffsetBudget; ring
         _ ≤ (2048*(J:ℝ)^3)*(1/b^5) :=
           mul_le_mul_of_nonneg_left p.step_square (by positivity)
         _ = (2048*(J:ℝ)^3)/b^5 := by ring
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hb 4) hb45
  have hl : h^2*Real.log (2560*b^2) ≤ 2562/b^4 := by
    calc _ ≤ h^2*(2562*b) := mul_le_mul_of_nonneg_left (two_start_covariance_logarithm_bound p.large) (sq_nonneg h)
         _ ≤ (1/b^5)*(2562*b) := mul_le_mul_of_nonneg_right p.step_square_plain (by positivity)
         _ = _ := by field_simp
  have hs : h^2*(coarseTwoStartOffsetBudget J d1 + Real.log (2560*b^2)) ≤
      2369*(J:ℝ)^3/b^4 := by
    calc _ ≤ 2048*(J:ℝ)^3/b^4 + 2562/b^4 := by nlinarith
         _ = (2048*(J:ℝ)^3+2562)/b^4 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (pow_nonneg hb.le 4)
  have hbig := p.two_start_hull_cubic_budget
  have hb24 : b^2 ≤ b^4 := pow_le_pow_right₀ p.large.le (by decide)
  have h9 : 9*b ≤ b^4 := by
    have hb200 := p.two_start_pairwise_scale
    have hm := mul_nonneg hb.le (show 0 ≤ b-9 by linarith)
    nlinarith
  have hlast : 64*34*(2369*(J:ℝ)^3/b^4) ≤ 1/160 := by
    rw [show 64*34*(2369*(J:ℝ)^3/b^4) = (64*34*2369*(J:ℝ)^3)/b^4 by ring]
    apply (div_le_iff₀ (pow_pos hb 4)).mpr
    nlinarith
  have hf := (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 64*34)).trans hlast
  nlinarith

theorem two_start_covariance_floor (p : CoarseTrajectoryScale J b d1 h L Cstar) :
    0 < 1/b^2 ∧ 1/b^2 ≤ 1 ∧ 1/b^2 ≤ 24*L := by
  refine ⟨by positivity [p.b_pos], ?_, ?_⟩
  · exact (div_le_one (pow_pos p.b_pos 2)).mpr (one_le_pow₀ p.large.le)
  · have := p.tolerance_lower
    have := p.tolerance_pos
    linarith

/-- The literal offset modulus inherits the paid logarithmic guard. -/
theorem two_start_covariance_norm_guard (p : CoarseTrajectoryScale J b d1 h L Cstar)
    {c : ℂ} (hc : ‖c‖≤34*h^2) :
    64*‖c‖*(coarseTwoStartOffsetBudget J d1 + Real.log (2560*b^2))≤1/160 := by
  have harg : 1≤2560*b^2 := by nlinarith [one_le_pow₀ p.large.le (n := 2)]
  have hlog : 0≤Real.log (2560*b^2) := Real.log_nonneg harg
  have hD : 0≤coarseTwoStartOffsetBudget J d1 := by linarith [p.two_start_offset_budget_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
    (add_nonneg hD hlog)).trans p.two_start_covariance_source_guard

/-- The floor used in the covariance proof has exactly the displayed logarithm. -/
theorem two_start_covariance_log_identity (p : CoarseTrajectoryScale J b d1 h L Cstar) :
    (8:ℝ)*2/((1/160)*(1/b^2))=2560*b^2 := by
  have hb := p.b_pos.ne'
  field_simp
  norm_num

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
