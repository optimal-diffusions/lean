import SqrtDiffusion.Posterior.TrajectoryNeighborhood.SharpCommonCentre

/-! # A source-scale common-centre budget at the genuine exponent 1/32 -/
noncomputable section
namespace SqrtDiffusion.Posterior

/-- The covariance-sensitive common-centre budget is linear in `D`, `Q*L` and `δ²`. -/
theorem sharpCommonCentre_budget {Q L D V δ : ℝ} (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1/2)
    (hL : 0 ≤ L) (hD : 1 ≤ D) (hV : 1 ≤ V) (hV2 : V ≤ 2) (hδ : 0 ≤ δ) :
    D + sharpCommonCentreOffset Q L (1/32) D (commonCentreWidth Q L V δ) / 80 ≤
      6 * D + Q * L + δ ^ 2 := by
  let q := Q * L
  let t := Real.sqrt (8 * q)
  let W := commonCentreWidth Q L V δ
  have hq : 0 ≤ q := mul_nonneg hQ hL
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 8 * q := Real.sq_sqrt (by positivity)
  have hW : 0 ≤ W := by dsimp [W, commonCentreWidth]; positivity
  have hWt : W ≤ 2 * t + δ := by
    dsimp [W, commonCentreWidth, t, q]
    simpa only [mul_assoc] using add_le_add
      (mul_le_mul_of_nonneg_right hV2 (Real.sqrt_nonneg (8 * Q * L))) (le_refl δ)
  have htW : t * W ≤ 18 * q + δ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hWt ht
    nlinarith [sq_nonneg (t / 2 - δ)]
  have hW2 : W ^ 2 / 2 ≤ 32 * q + δ ^ 2 := by
    have hp : W ^ 2 ≤ (2 * t + δ) ^ 2 := pow_le_pow_left₀ hW hWt 2
    nlinarith [sq_nonneg (2 * t - δ)]
  have hM : expMomentSecond (1/32) D ≤ 20480 * D ^ 2 := by
    norm_num [expMomentSecond]
    nlinarith [sq_nonneg (D - 1)]
  have h12 : 12 * Q * expMomentSecond (1/32) D ≤ 122880 * D ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : 12 * Q ≤ 6)
      (expMomentSecond_nonneg (1/32) D)
    nlinarith
  have hs : Real.sqrt (4 * Q * (3 * expMomentSecond (1/32) D + 2 * L * W ^ 2)) ≤
      384 * D + t * W := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have he : 4 * Q * (3 * expMomentSecond (1/32) D + 2 * L * W ^ 2) =
        12 * Q * expMomentSecond (1/32) D + t ^ 2 * W ^ 2 := by
      rw [ht2]; dsimp [q]; ring
    rw [he]
    nlinarith [sq_nonneg D, mul_nonneg (by linarith : 0 ≤ D) (mul_nonneg ht hW)]
  change D + sharpCommonCentreOffset Q L (1/32) D W / 80 ≤ _
  unfold sharpCommonCentreOffset
  dsimp only [q] at htW hW2 hq
  nlinarith [sq_nonneg δ]
end SqrtDiffusion.Posterior
