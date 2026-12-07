import SqrtDiffusion.Predictor.NovemberCausalCorrectorBridge

/-! The revised November drift coefficients hold uniformly up to eta = 1.
The factor multiplying the predictor defect is retained, so evaluation
at the endpoint eta = 1 never needs a derivative at the initial knot. -/

noncomputable section
namespace SqrtDiffusion.Corrector.RemainingDrift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coefficient_bounds_full_range {η τ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) :
    |(1 + η) * scale η τ| ≤ 2 * Real.exp 1 ∧
    |centeredCoefficient η τ| ≤ 4 * Real.exp 1 * η ∧
    |(1 - η) * (scale η τ)⁻¹| ≤ 1 - η := by
  let x := η * τ
  have hx0 : 0 ≤ x := mul_nonneg hη0 hτ0
  have hxη : x ≤ η := by
    dsimp [x]
    nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hτ)]
  have hxone : x ≤ 1 := hxη.trans hη
  have hb0 : 0 < Real.exp x := Real.exp_pos _
  have hb1 : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr hx0
  have hib0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hib1 : Real.exp (-x) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hx0)
  have hB : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hxone
  have hd0 : 0 ≤ Real.exp x - Real.exp (-x) := sub_nonneg.mpr (hib1.trans hb1)
  have hdecay : 1 - Real.exp (-(2*x)) ≤ 2*x := by
    linarith [Real.add_one_le_exp (-(2*x))]
  have hd : Real.exp x - Real.exp (-x) ≤ Real.exp x * (2*x) := by
    have hid : Real.exp (-x) = Real.exp x * Real.exp (-(2*x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hid, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left hdecay hb0.le
  have hη1 : 0 ≤ 1 - η := by linarith
  have hη2 : 0 ≤ 1 + η := by linarith
  have hD : (1 + η) * Real.exp x - (1 - η) * Real.exp (-x) =
      2 * η * Real.exp x + (1 - η) * (Real.exp x - Real.exp (-x)) := by ring
  unfold centeredCoefficient scale
  change |(1+η)*Real.exp x| ≤ _ ∧
    |(1+η)*Real.exp x - (1-η)*(Real.exp x)⁻¹| ≤ _ ∧
    |(1-η)*(Real.exp x)⁻¹| ≤ _
  rw [← Real.exp_neg]
  constructor
  · rw [abs_of_nonneg (mul_nonneg hη2 hb0.le)]
    exact mul_le_mul (by linarith) hB hb0.le (by norm_num)
  constructor
  · rw [hD, abs_of_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη0) hb0.le) (mul_nonneg hη1 hd0))]
    have hpart1 : 2 * η * Real.exp x ≤ 2 * η * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have hpart2 : (1-η)*(Real.exp x-Real.exp (-x)) ≤ Real.exp x-Real.exp (-x) := by
      simpa using mul_le_mul_of_nonneg_right (show 1-η ≤ 1 by linarith) hd0
    have hpart3 : Real.exp x * (2*x) ≤ Real.exp 1 * (2*η) :=
      mul_le_mul hB (by linarith) (by positivity) (Real.exp_pos _).le
    nlinarith only [hpart1, hpart2, hd, hpart3]
  · rw [abs_of_nonneg (mul_nonneg hη1 hib0.le)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hib1 hη1

theorem norm_residual_le_full_range {η τ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1)
    (cache displacementVelocity mean centered tilt defect : E)
    (hmean : mean = representedMean η τ cache centered tilt)
    (hvelocity : displacementVelocity = centered - defect) :
    ‖(1+η) • mean - forcing η τ cache displacementVelocity‖ ≤
      (2 * Real.exp 1) * ‖tilt‖ +
      (4 * Real.exp 1 * η) * ‖centered‖ + (1-η)*‖defect‖ := by
  rw [residual_eq η τ _ _ _ _ _ _ hmean hvelocity]
  have h := coefficient_bounds_full_range hη0 hη hτ0 hτ
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg defect)

/-- At eta = 1 the guide's forcing is independent of the predictor derivative. -/
theorem forcing_one (τ : ℝ) (cache displacementVelocity : E) :
    forcing 1 τ cache displacementVelocity = (2*Real.exp τ) • cache := by
  norm_num [forcing]

end SqrtDiffusion.Corrector.RemainingDrift

namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Corrector.RemainingDrift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem causal_remaining_drift_full_range {r : ℕ}
    (m : NodalMesh r) (w : CellWeights m)
    (z cache : E) (oracle : ℕ → E → E)
    (posterior : ℝ → E → E) (i : ℕ)
    {η τ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) (mean tilt : E)
    (hmean : let t := lag η τ
      let x := causalPoint m w z cache oracle i t
      mean = representedMean η τ cache (posterior t x - Real.exp t • cache) tilt) :
    let t := lag η τ
    let x := causalPoint m w z cache oracle i t
    let v := causalVelocity m w z cache oracle i t
    ‖(1+η) • mean - forcing η τ cache (v - Real.exp t • cache)‖ ≤
      (2 * Real.exp 1) * ‖tilt‖ +
      (4 * Real.exp 1 * η) * ‖posterior t x - Real.exp t • cache‖ +
      (1-η)*‖posterior t x - v‖ := by
  dsimp only at hmean ⊢
  let t := lag η τ
  let x := causalPoint m w z cache oracle i t
  let v := causalVelocity m w z cache oracle i t
  have hv : v - Real.exp t • cache =
      (posterior t x - Real.exp t • cache) - (posterior t x-v) := by abel
  exact norm_residual_le_full_range hη0 hη hτ0 hτ cache
    (v - Real.exp t • cache) mean (posterior t x - Real.exp t • cache)
    tilt (posterior t x-v) hmean hv

end SqrtDiffusion.Predictor.NovemberCausal
