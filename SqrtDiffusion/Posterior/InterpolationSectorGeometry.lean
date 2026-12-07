import SqrtDiffusion.Posterior.InterpolationMeasure
import SqrtDiffusion.Posterior.AnalyticExponentialIntegral

/-!
# A uniform disk inside the interpolation sector

The radius and enlarged sector depend only on the fixed cap and sector.
No division by individual real coefficients is used, including at zero.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SqrtDiffusion.Posterior

/-- A uniform radius preserving the strict interpolation cap. -/
def interpolationSectorRadius (K σ₀ : ℝ) : ℝ := (1 - 2 * σ₀) / (4 * (1 + K))

/-- The enlarged strict cap. -/
def interpolationSectorCap (σ₀ : ℝ) : ℝ := (σ₀ + 1 / 2) / 2

theorem interpolationSectorRadius_pos {K σ₀ : ℝ} (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2) :
    0 < interpolationSectorRadius K σ₀ := by
  unfold interpolationSectorRadius
  apply div_pos <;> linarith

theorem interpolationSectorRadius_mul {K σ₀ : ℝ} (hK : 0 ≤ K) :
    interpolationSectorRadius K σ₀ * (1 + K) = (1 - 2 * σ₀) / 4 := by
  unfold interpolationSectorRadius
  field_simp

theorem interpolationSectorRadius_margin {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) :
    interpolationSectorRadius K σ₀ * (1 + K) ≤ 1 / 4 := by
  rw [interpolationSectorRadius_mul hK]
  linarith

theorem interpolationSectorCap_lt_half {σ₀ : ℝ} (hcap : σ₀ < 1 / 2) :
    interpolationSectorCap σ₀ < 1 / 2 := by
  unfold interpolationSectorCap
  linarith

/-- Multiplication by a disk parameter changes the coefficient by at most its sector norm. -/
theorem norm_mul_sub_le_sector_radius {θ σ : ℂ} {K σ₀ : ℝ}
    (hre : 0 ≤ σ.re) (him : |σ.im| ≤ K * σ.re)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    ‖θ * σ - σ‖ ≤ interpolationSectorRadius K σ₀ * (1 + K) * σ.re := by
  have hR : 0 ≤ interpolationSectorRadius K σ₀ := (norm_nonneg _).trans hθ
  calc
    ‖θ * σ - σ‖ = ‖θ - 1‖ * ‖σ‖ := by
      have heq : θ * σ - σ = (θ - 1) * σ := by ring
      rw [heq, norm_mul]
    _ ≤ interpolationSectorRadius K σ₀ * ((1 + K) * σ.re) :=
      mul_le_mul hθ (norm_le_sector hre him) (norm_nonneg _) hR
    _ = _ := by ring

/-- The real coefficient retains at least three quarters of its original mass. -/
theorem re_mul_ge_three_quarters {θ σ : ℂ} {K σ₀ : ℝ}
    (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hre : 0 ≤ σ.re) (him : |σ.im| ≤ K * σ.re)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    (3 / 4 : ℝ) * σ.re ≤ (θ * σ).re := by
  have hnorm := norm_mul_sub_le_sector_radius hre him hθ
  have hmargin := mul_le_mul_of_nonneg_right (interpolationSectorRadius_margin hK hσ₀) hre
  have habs := Complex.abs_re_le_norm (θ * σ - σ)
  simp only [Complex.sub_re] at habs
  have hlo := neg_abs_le ((θ * σ).re - σ.re)
  linarith

theorem re_mul_nonneg_of_sector_disk {θ σ : ℂ} {K σ₀ : ℝ}
    (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hre : 0 ≤ σ.re) (him : |σ.im| ≤ K * σ.re)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    0 ≤ (θ * σ).re := by
  have h := re_mul_ge_three_quarters hK hσ₀ hre him hθ
  linarith

/-- The transformed coefficient lies in the enlarged fixed sector. -/
theorem im_mul_le_enlarged_sector {θ σ : ℂ} {K σ₀ : ℝ}
    (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hre : 0 ≤ σ.re) (him : |σ.im| ≤ K * σ.re)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    |(θ * σ).im| ≤ (2 * K + 1) * (θ * σ).re := by
  have hnorm := norm_mul_sub_le_sector_radius hre him hθ
  have hmargin := mul_le_mul_of_nonneg_right (interpolationSectorRadius_margin hK hσ₀) hre
  have habs := Complex.abs_im_le_norm (θ * σ - σ)
  have htri : |(θ * σ).im| ≤ |σ.im| + |(θ * σ - σ).im| := by
    have heq : (θ * σ).im = σ.im + (θ * σ - σ).im := by simp
    rw [heq]
    exact abs_add_le _ _
  have hlo := re_mul_ge_three_quarters hK hσ₀ hre him hθ
  have hscaled := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 2 * K + 1)
  nlinarith [mul_nonneg hK hre]

/-- The upper real-mass bound preserves the original coefficient factor. -/
theorem re_mul_le_sector_factor {θ σ : ℂ} {K σ₀ : ℝ}
    (hre : 0 ≤ σ.re) (him : |σ.im| ≤ K * σ.re)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    (θ * σ).re ≤ (1 + interpolationSectorRadius K σ₀ * (1 + K)) * σ.re := by
  have hnorm := norm_mul_sub_le_sector_radius hre him hθ
  have habs := Complex.abs_re_le_norm (θ * σ - σ)
  simp only [Complex.sub_re] at habs
  have hself := le_abs_self ((θ * σ).re - σ.re)
  nlinarith

theorem sum_re_mul_le_sector_factor {ι : Type*} (s : Finset ι) (σ : ι → ℂ)
    {θ : ℂ} {K σ₀ : ℝ} (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    ∑ i ∈ s, (θ * σ i).re ≤
      (1 + interpolationSectorRadius K σ₀ * (1 + K)) * ∑ i ∈ s, (σ i).re := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => re_mul_le_sector_factor (hre i hi) (him i hi) hθ)

/-- The transformed total mass remains below a strictly sub-half cap. -/
theorem sum_re_mul_le_enlarged_cap {ι : Type*} (s : Finset ι) (σ : ι → ℂ)
    {θ : ℂ} {K σ₀ : ℝ} (hK : 0 ≤ K) (_hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    ∑ i ∈ s, (θ * σ i).re ≤ interpolationSectorCap σ₀ := by
  have hR := (interpolationSectorRadius_pos hK hcap).le
  calc
    _ ≤ (1 + interpolationSectorRadius K σ₀ * (1 + K)) * ∑ i ∈ s, (σ i).re :=
      sum_re_mul_le_sector_factor s σ hre him hθ
    _ ≤ (1 + interpolationSectorRadius K σ₀ * (1 + K)) * σ₀ :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ interpolationSectorCap σ₀ := by
      rw [interpolationSectorRadius_mul hK]
      unfold interpolationSectorCap
      nlinarith [sq_nonneg (σ₀ - 1 / 2)]

/-- A zero real coefficient is exactly zero, so no inactive coordinate is divided by. -/
theorem sector_coefficient_eq_zero {σ : ℂ} {K : ℝ} (hre : σ.re = 0)
    (him : |σ.im| ≤ K * σ.re) : σ = 0 := by
  have himzero : σ.im = 0 := by simpa [hre] using him
  exact Complex.ext (by simpa using hre) (by simpa using himzero)

/-- The rectangle corner displacement has an elementary bound avoiding a square root. -/
theorem norm_exponentialRectangleVertex_sub_le {θ₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (ε δ : Bool) : ‖exponentialRectangleVertex θ₀ r ε δ - θ₀‖ ≤ 4 * r := by
  have hsign (b : Bool) : ‖(rectangleSign b : ℂ)‖ = 1 := by
    cases b <;> norm_num [rectangleSign]
  have hcorner : ‖(rectangleSign ε : ℂ) + Complex.I * (rectangleSign δ : ℂ)‖ ≤ 2 := by
    calc
      _ ≤ ‖(rectangleSign ε : ℂ)‖ + ‖Complex.I * (rectangleSign δ : ℂ)‖ := norm_add_le _ _
      _ = 2 := by rw [norm_mul, hsign, hsign]; norm_num
  simp only [exponentialRectangleVertex, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]
  norm_num
  nlinarith

/-- All four analytic vertices are admissible at centers in the closed half-radius disk. -/
theorem exponentialRectangleVertex_mem_sector_disk {θ₀ : ℂ} {K σ₀ : ℝ}
    (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2)
    (hθ₀ : ‖θ₀ - 1‖ ≤ interpolationSectorRadius K σ₀ / 2) (ε δ : Bool) :
    ‖exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 8) ε δ - 1‖ ≤
      interpolationSectorRadius K σ₀ := by
  have hR := interpolationSectorRadius_pos hK hcap
  have hv := norm_exponentialRectangleVertex_sub_le (θ₀ := θ₀)
    (r := interpolationSectorRadius K σ₀ / 8) (by positivity) ε δ
  have htri := norm_add_le
    (exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 8) ε δ - θ₀) (θ₀ - 1)
  have heq : exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 8) ε δ - θ₀ +
      (θ₀ - 1) = exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 8) ε δ - 1 := by ring
  rw [heq] at htri
  linarith

/-- A smaller local rectangle lies strictly inside the sector disk on a larger open neighborhood. -/
theorem exponentialRectangleVertex_mem_open_sector_disk {θ₀ : ℂ} {K σ₀ : ℝ}
    (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2)
    (hθ₀ : ‖θ₀ - 1‖ < 3 * interpolationSectorRadius K σ₀ / 4) (ε δ : Bool) :
    ‖exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 16) ε δ - 1‖ <
      interpolationSectorRadius K σ₀ := by
  have hR := interpolationSectorRadius_pos hK hcap
  have hv := norm_exponentialRectangleVertex_sub_le (θ₀ := θ₀)
    (r := interpolationSectorRadius K σ₀ / 16) (by positivity) ε δ
  have htri := norm_add_le
    (exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 16) ε δ - θ₀) (θ₀ - 1)
  have heq : exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 16) ε δ - θ₀ +
      (θ₀ - 1) = exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 16) ε δ - 1 := by ring
  rw [heq] at htri
  linarith

theorem norm_le_one_add_sector_radius {θ : ℂ} {K σ₀ : ℝ}
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    ‖θ‖ ≤ 1 + interpolationSectorRadius K σ₀ := by
  have h := norm_add_le (θ - 1) (1 : ℂ)
  simpa [add_comm] using h.trans (by simpa [add_comm] using add_le_add_right hθ 1)

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
/-- Radial multiplication of the exponent is exactly coefficient multiplication. -/
theorem interpolationWeight_mul_coefficients (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (θ : ℂ) (x : Ω) :
    interpolationWeight s (fun i => θ * σ i) ℓ x =
      Complex.exp (θ * interpolationExponent s σ ℓ x) := by
  unfold interpolationWeight interpolationExponent
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i hi => by ring)

/-- Every weight in the sector disk is genuinely square-integrable. -/
theorem memLp_radial_interpolationWeight_two [IsProbabilityMeasure μ]
    (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ)
    (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {θ : ℂ} {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    MemLp (fun x => Complex.exp (θ * interpolationExponent s σ ℓ x)) 2 μ := by
  have hsum := sum_re_mul_le_enlarged_cap s σ hK hσ₀ hcap hre him hmass hθ
  have hhalf := interpolationSectorCap_lt_half hcap
  have h := memLp_interpolationWeight_two s (fun i => θ * σ i) ℓ hmeas hnorm
    (fun i hi => re_mul_nonneg_of_sector_disk hK hσ₀ (hre i hi) (him i hi) hθ)
    (by linarith)
  have heq : interpolationWeight s (fun i => θ * σ i) ℓ =
      fun x => Complex.exp (θ * interpolationExponent s σ ℓ x) :=
    funext (interpolationWeight_mul_coefficients s σ ℓ θ)
  rw [← heq]
  exact h

/-- The four local analytic vertices have actual likelihood integrability. -/
theorem integrable_radial_interpolation_rectangle_vertices [IsProbabilityMeasure μ]
    (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ)
    (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {θ₀ : ℂ} {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hθ₀ : ‖θ₀ - 1‖ < 3 * interpolationSectorRadius K σ₀ / 4) :
    ∀ ε δ : Bool, Integrable (fun x => Complex.exp
      (exponentialRectangleVertex θ₀ (interpolationSectorRadius K σ₀ / 16) ε δ *
        interpolationExponent s σ ℓ x)) μ := by
  intro ε δ
  apply (memLp_radial_interpolationWeight_two s σ ℓ hmeas hnorm hK hσ₀ hcap hre him hmass
    (exponentialRectangleVertex_mem_open_sector_disk hK hcap hθ₀ ε δ).le).integrable
  norm_num

/-- Actual radial derivative on a neighborhood of the closed half-radius disk. -/
theorem hasDerivAt_radial_interpolationIntegral [IsProbabilityMeasure μ]
    (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ)
    (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {θ : ℂ} {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hθ : ‖θ - 1‖ < 3 * interpolationSectorRadius K σ₀ / 4) :
    Integrable (fun x => interpolationExponent s σ ℓ x *
      Complex.exp (θ * interpolationExponent s σ ℓ x)) μ ∧
      HasDerivAt (exponentialIntegral μ (interpolationExponent s σ ℓ))
        (∫ x, interpolationExponent s σ ℓ x *
          Complex.exp (θ * interpolationExponent s σ ℓ x) ∂μ) θ := by
  have hR := interpolationSectorRadius_pos hK hcap
  apply hasDerivAt_exponentialIntegral_of_rectangle
    (measurable_interpolationExponent s σ ℓ hmeas)
    (θ₀ := θ) (r := interpolationSectorRadius K σ₀ / 16) (by positivity)
    (by simpa using (show (0 : ℝ) < interpolationSectorRadius K σ₀ / 16 by positivity))
  exact integrable_radial_interpolation_rectangle_vertices s σ ℓ hmeas hnorm
    hK hσ₀ hcap hre him hmass hθ

theorem differentiableOn_radial_interpolationIntegral [IsProbabilityMeasure μ]
    (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ)
    (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀) :
    DifferentiableOn ℂ (exponentialIntegral μ (interpolationExponent s σ ℓ))
      (Metric.ball 1 (3 * interpolationSectorRadius K σ₀ / 4)) := by
  intro θ hθ
  have hθ' : ‖θ - 1‖ < 3 * interpolationSectorRadius K σ₀ / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hθ
  exact (hasDerivAt_radial_interpolationIntegral s σ ℓ hmeas hnorm
    hK hσ₀ hcap hre him hmass hθ').2.differentiableAt.differentiableWithinAt

end SqrtDiffusion.Posterior
