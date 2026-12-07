import SqrtDiffusion.Channel.CompactTestTaylor

/-! # Quadratic/quartic control of the genuine compact-C² Taylor remainder -/
noncomputable section
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]

/-- Uniform small-increment control plus the global bound gives a moment-ready
estimate, without a third derivative or a random continuity modulus. -/
theorem compactTestTaylorRemainder_mixed_bound
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z d : EuclideanSpace ℝ ι,
      |compactTestTaylorRemainder f z d| ≤ ε * ‖d‖^2 + C * ‖d‖^4 := by
  obtain ⟨K,hK,hglobal⟩ := compactTestTaylorRemainder_global_bound hf hc
  obtain ⟨δ,hδ,hsmall⟩ := compactTestTaylorRemainder_small_increment hf hc hε
  refine ⟨K/δ^2, div_nonneg hK (sq_nonneg δ), ?_⟩
  intro z d
  by_cases hd : ‖d‖ ≤ δ
  · exact (hsmall z d hd).trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hK (sq_nonneg δ)) (by positivity)))
  · have hs : δ^2 ≤ ‖d‖^2 := sq_le_sq₀ hδ.le (norm_nonneg _) |>.2 (le_of_not_ge hd)
    have hfour : δ^2 * ‖d‖^2 ≤ ‖d‖^4 := by
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖d‖)]
    have hlarge : K * ‖d‖^2 ≤ (K/δ^2) * ‖d‖^4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
      nlinarith [mul_le_mul_of_nonneg_left hfour hK]
    exact (hglobal z d).trans (hlarge.trans (le_add_of_nonneg_left
      (mul_nonneg hε.le (sq_nonneg ‖d‖))))

end SqrtDiffusion.Channel
