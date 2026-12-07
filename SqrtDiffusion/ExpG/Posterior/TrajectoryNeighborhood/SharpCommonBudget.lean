import SqrtDiffusion.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # A source-scale common-centre budget at every exponent `0 < θ ≤ 1/32`

Generic-exponent version of `Posterior.sharpCommonCentre_budget` (which is the case `θ = 1/32`):
the common-centre budget `6 D + Q L + δ²` does not depend on `θ`, because the factor `1/θ` of the
second moment `expMomentSecond θ D = 4 (D² + 4)/θ²` is cancelled by `θ' = 2θ/5`. -/
noncomputable section
namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior

/-- The covariance-sensitive common-centre budget is linear in `D`, `Q*L` and `δ²`
(exponent `θ' = 2θ/5`, `0 < θ ≤ 1/32`). -/
theorem sharpCommonCentre_budget {θ Q L D V δ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 32)
    (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1 / 2)
    (hL : 0 ≤ L) (hD : 1 ≤ D) (hV : 1 ≤ V) (hV2 : V ≤ 2) (hδ : 0 ≤ δ) :
    D + (2 * θ / 5) * sharpCommonCentreOffset Q L θ D (commonCentreWidth Q L V δ) ≤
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
  set θ' := 2 * θ / 5 with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hθ'1 : θ' ≤ 1 / 80 := by rw [hθ']; linarith
  -- the second moment `expMomentSecond θ D = 4 (D² + 4)/θ²` times `θ'²` is at most `(24/5)² D²/…`
  have hM : expMomentSecond θ D ≤ 20 * D ^ 2 / θ ^ 2 := by
    unfold expMomentSecond
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (D - 1)]
  have h12 : 12 * Q * expMomentSecond θ D ≤ (12 * D / θ) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : 12 * Q ≤ 6)
      (expMomentSecond_nonneg θ D)
    have h120 : 6 * (20 * D ^ 2 / θ ^ 2) ≤ (12 * D / θ) ^ 2 := by
      rw [div_pow, mul_pow]
      have : 0 < θ ^ 2 := by positivity
      rw [← sub_nonneg]
      have e : (12 ^ 2 * D ^ 2 / θ ^ 2) - 6 * (20 * D ^ 2 / θ ^ 2) = 24 * D ^ 2 / θ ^ 2 := by
        field_simp; ring
      rw [e]; positivity
    nlinarith [mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 6)]
  have hs : Real.sqrt (4 * Q * (3 * expMomentSecond θ D + 2 * L * W ^ 2)) ≤
      12 * D / θ + t * W := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have he : 4 * Q * (3 * expMomentSecond θ D + 2 * L * W ^ 2) =
        12 * Q * expMomentSecond θ D + t ^ 2 * W ^ 2 := by
      rw [ht2]; dsimp [q]; ring
    rw [he]
    have hc : 0 ≤ 12 * D / θ * (t * W) := by
      have : 0 ≤ D := by linarith
      positivity
    nlinarith [sq_nonneg (t * W)]
  have hsθ : θ' * Real.sqrt (4 * Q * (3 * expMomentSecond θ D + 2 * L * W ^ 2)) ≤
      24 / 5 * D + θ' * (t * W) := by
    have := mul_le_mul_of_nonneg_left hs hθ'0.le
    have e : θ' * (12 * D / θ) = 24 / 5 * D := by
      rw [hθ']; field_simp; ring
    nlinarith
  unfold sharpCommonCentreOffset
  dsimp only [q] at htW hW2 hq
  have hA : θ' * (16 * Q * L) ≤ 16 * (Q * L) / 80 := by
    have := mul_le_mul_of_nonneg_right hθ'1 (by positivity : 0 ≤ 16 * Q * L)
    nlinarith
  have hB : θ' * (t * W) ≤ (18 * (Q * L) + δ ^ 2) / 80 := by
    have h1 := mul_le_mul_of_nonneg_left htW hθ'0.le
    have h2 := mul_le_mul_of_nonneg_right hθ'1 (by positivity : 0 ≤ 18 * (Q * L) + δ ^ 2)
    nlinarith
  have hC : θ' * (W ^ 2 / 2) ≤ (32 * (Q * L) + δ ^ 2) / 80 := by
    have h1 := mul_le_mul_of_nonneg_left hW2 hθ'0.le
    have h2 := mul_le_mul_of_nonneg_right hθ'1 (by positivity : 0 ≤ 32 * (Q * L) + δ ^ 2)
    nlinarith
  have hexp : θ' * (16 * Q * L + Real.sqrt (4 * Q * (3 * expMomentSecond θ D + 2 * L * W ^ 2)) + W ^ 2 / 2) =
      θ' * (16 * Q * L) + θ' * Real.sqrt (4 * Q * (3 * expMomentSecond θ D + 2 * L * W ^ 2)) +
        θ' * (W ^ 2 / 2) := by ring
  rw [hexp]
  nlinarith [sq_nonneg δ]

end SqrtDiffusion.RhoJ.ExpG
