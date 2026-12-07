import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic remaining-drift adapter for the pinned main_upper proof.
It assumes, and does not prove, the posterior mean representation at the Gaussian observation.
No probability, process, regularity, or posterior-moment theorem is asserted here. -/

noncomputable section

namespace SqrtDiffusion.Corrector.RemainingDrift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lagged elapsed time, as in eq:guiding-forcing. -/
def lag (η τ : ℝ) : ℝ := (1 - η) * τ

/-- The rescaling of the extra Gaussian observation. -/
def scale (η τ : ℝ) : ℝ := Real.exp (η * τ)

/-- The guiding forcing, where displacementVelocity is the a.e. derivative of Δ. -/
def forcing (η τ : ℝ) (cache displacementVelocity : E) : E :=
  ((1 + η) * Real.exp τ) • cache +
    ((1 - η) * (scale η τ)⁻¹) • displacementVelocity

/-- The expression provided by the Gaussian posterior identity, not a definition of a posterior. -/
def representedMean (η τ : ℝ) (cache centered tilt : E) : E :=
  scale η τ • (Real.exp (lag η τ) • cache + centered + tilt)

def centeredCoefficient (η τ : ℝ) : ℝ :=
  (1 + η) * scale η τ - (1 - η) * (scale η τ)⁻¹

/-- Exact identity of eq:computed-guide-residual. The sign convention is defect =
posterior mean minus predictor velocity, hence displacementVelocity = centered − defect. -/
theorem residual_eq (η τ : ℝ) (cache displacementVelocity mean centered tilt defect : E)
    (hmean : mean = representedMean η τ cache centered tilt)
    (hvelocity : displacementVelocity = centered - defect) :
    (1 + η) • mean - forcing η τ cache displacementVelocity =
      ((1 + η) * scale η τ) • tilt +
      centeredCoefficient η τ • centered +
      ((1 - η) * (scale η τ)⁻¹) • defect := by
  have hexp : Real.exp τ = scale η τ * Real.exp (lag η τ) := by
    unfold scale lag
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hmean, hvelocity]
  unfold representedMean forcing centeredCoefficient
  rw [hexp]
  module

/-- Explicit constants for the deterministic coefficient bound; unlike the probability
argument this calculation also allows η=0 and holds at both time endpoints. -/
theorem coefficient_bounds {η τ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1/2)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) :
    |(1 + η) * scale η τ| ≤ (3/2) * Real.exp (1/2) ∧
    |centeredCoefficient η τ| ≤ 4 * Real.exp (1/2) * η ∧
    |(1 - η) * (scale η τ)⁻¹| ≤ 1 := by
  let x := η * τ
  have hx0 : 0 ≤ x := mul_nonneg hη0 hτ0
  have hxη : x ≤ η := by
    dsimp [x]
    nlinarith [mul_nonneg hη0 (sub_nonneg.mpr hτ)]
  have hxhalf : x ≤ 1/2 := hxη.trans hη
  have hb0 : 0 < Real.exp x := Real.exp_pos _
  have hb1 : 1 ≤ Real.exp x := by simpa using Real.exp_le_exp.mpr hx0
  have hib0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hib1 : Real.exp (-x) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hx0)
  have hB : Real.exp x ≤ Real.exp (1/2) := Real.exp_le_exp.mpr hxhalf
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
    have hpart1 : 2 * η * Real.exp x ≤ 2 * η * Real.exp (1/2) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have hpart2 : (1-η)*(Real.exp x-Real.exp (-x)) ≤ Real.exp x-Real.exp (-x) := by
      simpa using mul_le_mul_of_nonneg_right (show 1-η ≤ 1 by linarith) hd0
    have hpart3 : Real.exp x * (2*x) ≤ Real.exp (1/2) * (2*η) :=
      mul_le_mul hB (by linarith) (by positivity) (Real.exp_pos _).le
    nlinarith only [hpart1, hpart2, hd, hpart3]
  · rw [abs_of_nonneg (mul_nonneg hη1 hib0.le)]
    simpa using mul_le_mul (show 1 - η ≤ 1 by linarith) hib1 hib0.le (by norm_num)

theorem norm_residual_le {η τ : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1/2)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1)
    (cache displacementVelocity mean centered tilt defect : E)
    (hmean : mean = representedMean η τ cache centered tilt)
    (hvelocity : displacementVelocity = centered - defect) :
    ‖(1+η) • mean - forcing η τ cache displacementVelocity‖ ≤
      ((3/2) * Real.exp (1/2)) * ‖tilt‖ +
      (4 * Real.exp (1/2) * η) * ‖centered‖ + ‖defect‖ := by
  rw [residual_eq η τ _ _ _ _ _ _ hmean hvelocity]
  have h := coefficient_bounds hη0 hη hτ0 hτ
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg defect)

end SqrtDiffusion.Corrector.RemainingDrift
