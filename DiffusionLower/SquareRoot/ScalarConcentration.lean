import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Scalar probability tools for the actual posterior information tail

These generic lemmas derive centered cumulant bounds from genuine tilted
variances and derive two-sided tails from genuine exponential moments.
Actual Gaussian posterior applications discharge every displayed hypothesis.
-/

open MeasureTheory ProbabilityTheory

namespace DiffusionLower.SquareRoot.ScalarConcentration
noncomputable section

/-- Elementary quadratic bound on the corrected negative logarithm. -/
theorem neg_log_one_sub_sub_le {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    -Real.log (1 - θ) - θ ≤ 2 * θ ^ 2 := by
  have hθupper : θ ≤ 1 / 2 := (abs_le.mp hθ).2
  have hd : 0 < 1 - θ := by linarith
  calc
    -Real.log (1 - θ) - θ ≤ (1 - θ)⁻¹ - 1 - θ := by
      linarith [Real.one_sub_inv_le_log_of_pos hd]
    _ = θ ^ 2 / (1 - θ) := by field_simp; ring
    _ ≤ 2 * θ ^ 2 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith [mul_nonneg (sq_nonneg θ) (show 0 ≤ 1 - 2 * θ by linarith)]

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
  {X : α → ℝ}

/-- Exact centering leaves the normalized exponential tilt unchanged. -/
theorem tilted_centered_eq (θ c : ℝ) :
    μ.tilted (fun y => θ * (X y - c)) = μ.tilted (fun y => θ * X y) := by
  have h : (fun y => θ * (X y - c)) =
      (fun _ => -θ * c) + (fun y => θ * X y) := by
    funext y
    simp only [Pi.add_apply]
    ring
  rw [h, ← tilted_tilted (integrable_const (Real.exp (-θ * c)))]
  rw [tilted_const]

omit [IsProbabilityMeasure μ] in
/-- Centering preserves genuine exponential integrability. -/
theorem integrable_exp_mul_centered (hExp : ∀ θ : ℝ, Integrable (fun y => Real.exp (θ * X y)) μ)
    (θ c : ℝ) : Integrable (fun y => Real.exp (θ * (X y - c))) μ := by
  have h := (hExp θ).mul_const (Real.exp (-θ * c))
  convert h using 1
  funext y
  rw [← Real.exp_add]
  congr 1
  ring

/-- Taylor's actual cumulant remainder bounds a centered variable, for positive parameters. -/
theorem cgf_le_of_tilted_variance_pos
    (hExp : ∀ θ : ℝ, Integrable (fun y => Real.exp (θ * X y)) μ)
    (hcenter : ∫ y, X y ∂μ = 0) {B : ℝ}
    (hVar : ∀ θ : ℝ, |θ| ≤ 1 / 2 →
      variance X (μ.tilted (fun y => θ * X y)) ≤ B)
    {θ : ℝ} (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2) :
    cgf X μ θ ≤ B * θ ^ 2 / 2 := by
  have hinterior : interior (integrableExpSet X μ) = Set.univ := by
    simp [integrableExpSet, hExp]
  obtain ⟨u, hu, heq⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul hθ hcenter
    (by rw [hinterior]; exact Set.subset_univ _)
  rw [heq, ← variance_tilted_mul (by rw [hinterior]; trivial)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hVar u (by rw [abs_of_pos hu.1]; linarith [hu.2]))
      (sq_nonneg θ)) (by norm_num)

/-- Taylor's cumulant estimate for both parameter signs. -/
theorem cgf_le_of_tilted_variance
    (hExp : ∀ θ : ℝ, Integrable (fun y => Real.exp (θ * X y)) μ)
    (hcenter : ∫ y, X y ∂μ = 0) {B : ℝ}
    (hVar : ∀ θ : ℝ, |θ| ≤ 1 / 2 →
      variance X (μ.tilted (fun y => θ * X y)) ≤ B)
    {θ : ℝ} (hθ : |θ| ≤ 1 / 2) : cgf X μ θ ≤ B * θ ^ 2 / 2 := by
  rcases lt_trichotomy 0 θ with hpos | rfl | hneg
  · exact cgf_le_of_tilted_variance_pos μ hExp hcenter hVar hpos ((abs_le.mp hθ).2)
  · simp
  · have hExpNeg (u : ℝ) : Integrable (fun y => Real.exp (u * (-X) y)) μ := by
      simpa only [Pi.neg_apply, mul_neg, neg_mul] using hExp (-u)
    have hcenterNeg : (∫ y, (-X) y ∂μ) = 0 := by simp only [Pi.neg_apply, integral_neg, hcenter, neg_zero]
    have hVarNeg (u : ℝ) (hu : |u| ≤ 1 / 2) :
        variance (-X) (μ.tilted (fun y => u * (-X) y)) ≤ B := by
      have ht : (fun y => u * (-X) y) = fun y => (-u) * X y := by
        funext y
        simp
      rw [ht, variance_neg]
      exact hVar (-u) (by simpa using hu)
    have h := cgf_le_of_tilted_variance_pos μ hExpNeg hcenterNeg hVarNeg
      (neg_pos.mpr hneg) (by linarith [(abs_le.mp hθ).1])
    simpa only [cgf_neg, neg_neg, neg_sq] using h

/-- A variance bound under the actual uncentered tilts gives the centered log-mgf bound. -/
theorem log_mgf_centered_le_of_tilted_variance
    (hXm : Measurable X) (hXi : Integrable X μ)
    (hExp : ∀ θ : ℝ, Integrable (fun y => Real.exp (θ * X y)) μ)
    {B : ℝ} (hVar : ∀ θ : ℝ, |θ| ≤ 1 / 2 →
      variance X (μ.tilted (fun y => θ * X y)) ≤ B)
    {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    Real.log (∫ y, Real.exp (θ * (X y - ∫ z, X z ∂μ)) ∂μ) ≤ B * θ ^ 2 / 2 := by
  apply cgf_le_of_tilted_variance μ
    (fun u => integrable_exp_mul_centered μ hExp u (∫ z, X z ∂μ))
  · rw [integral_sub hXi (integrable_const _)]
    simp
  · intro u hu
    rw [tilted_centered_eq μ]
    have := isProbabilityMeasure_tilted (hExp u)
    have hm : AEStronglyMeasurable X (μ.tilted (fun y => u * X y)) :=
      hXm.aestronglyMeasurable
    simpa only [sub_eq_add_neg, variance_add_const hm] using hVar u hu
  · exact hθ

/-- The optimized scalar exponent, retaining the exact quadratic/linear transition. -/
theorem chernoff_exponent_le {B m v : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m) (hv : 0 < v) :
    let θ := min (v / (2 * B * m)) (1 / 2);
    -θ * v + B * m * θ ^ 2 ≤ -(1 / (4 * B)) * min (v ^ 2 / m) v := by
  dsimp
  have hB0 : 0 < B := by linarith
  have hm0 : 0 < m := by linarith
  by_cases hsmall : v ≤ B * m
  · have ht : v / (2 * B * m) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * B * m)).mpr
      linarith
    rw [min_eq_left ht]
    calc
      -(v / (2 * B * m)) * v + B * m * (v / (2 * B * m)) ^ 2 =
          -(1 / (4 * B)) * (v ^ 2 / m) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr (by positivity))
  · have ht : 1 / 2 ≤ v / (2 * B * m) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * B * m)).mpr
      linarith
    rw [min_eq_right ht]
    calc
      -(1 / 2) * v + B * m * (1 / 2) ^ 2 ≤ -v / 4 := by nlinarith
      _ ≤ -(1 / (4 * B)) * v := by
        have hi : 1 / (4 * B) ≤ (1 : ℝ) / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        nlinarith [mul_nonneg (show 0 ≤ 1 / 4 - 1 / (4 * B) by linarith) hv.le]
      _ ≤ _ := mul_le_mul_of_nonpos_left (min_le_right _ _) (neg_nonpos.mpr (by positivity))

/-- Actual two-sided Chernoff bound from a local genuine cgf estimate. -/
theorem two_sided_tail_of_cgf
    (hExp : ∀ θ : ℝ, |θ| ≤ 1 / 2 → Integrable (fun y => Real.exp (θ * X y)) μ)
    {B m : ℝ} (hB : 1 ≤ B) (hm : 1 ≤ m)
    (hcgf : ∀ θ : ℝ, |θ| ≤ 1 / 2 → cgf X μ θ ≤ B * m * θ ^ 2)
    {v : ℝ} (hv : 0 < v) :
    μ.real {y | v < |X y|} ≤ 2 * Real.exp (-(1 / (4 * B)) * min (v ^ 2 / m) v) := by
  let θ := min (v / (2 * B * m)) (1 / 2)
  have hB0 : 0 < B := by linarith
  have hm0 : 0 < m := by linarith
  have hθ0 : 0 ≤ θ := le_min (by positivity) (by norm_num)
  have hθhalf : |θ| ≤ 1 / 2 := by rw [abs_of_nonneg hθ0]; exact min_le_right _ _
  have hexp : -θ * v + B * m * θ ^ 2 ≤ -(1 / (4 * B)) * min (v ^ 2 / m) v :=
    chernoff_exponent_le hB hm hv
  have hupper : μ.real {y | v ≤ X y} ≤
      Real.exp (-(1 / (4 * B)) * min (v ^ 2 / m) v) :=
    (measure_ge_le_exp_cgf v hθ0 (hExp θ hθhalf)).trans
      (Real.exp_le_exp.mpr ((add_le_add le_rfl (hcgf θ hθhalf)).trans hexp))
  have hlower : μ.real {y | X y ≤ -v} ≤
      Real.exp (-(1 / (4 * B)) * min (v ^ 2 / m) v) := by
    have h := measure_le_le_exp_cgf (-v) (neg_nonpos.mpr hθ0)
      (hExp (-θ) (by simpa only [abs_neg] using hθhalf))
    have he : -(-θ) * (-v) + cgf X μ (-θ) ≤ -θ * v + B * m * θ ^ 2 := by
      have hc := hcgf (-θ) (by simpa only [abs_neg] using hθhalf)
      nlinarith
    exact h.trans (Real.exp_le_exp.mpr (he.trans hexp))
  have hs : {y | v < |X y|} ⊆ {y | v ≤ X y} ∪ {y | X y ≤ -v} := by
    intro y hy
    rcases lt_abs.mp (show v < |X y| from hy) with h | h
    · exact Or.inl h.le
    · exact Or.inr (show X y ≤ -v by linarith)
  calc
    _ ≤ μ.real ({y | v ≤ X y} ∪ {y | X y ≤ -v}) := measureReal_mono hs
    _ ≤ μ.real {y | v ≤ X y} + μ.real {y | X y ≤ -v} := measureReal_union_le _ _
    _ ≤ _ := by linarith

end
end DiffusionLower.SquareRoot.ScalarConcentration
