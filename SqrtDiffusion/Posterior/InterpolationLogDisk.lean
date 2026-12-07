import SqrtDiffusion.Posterior.InterpolationSectorGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Liouville

/-!
# Logarithm and Cauchy estimates for the actual radial density integral

All conclusions concern radial complex differentiation of a normalized-density
family. No unrestricted coordinate derivative or KL identification is asserted.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators Topology

namespace SqrtDiffusion.Posterior

/-- A half-unit neighborhood of one avoids both zero and the logarithm's cut. -/
theorem mem_slitPlane_of_norm_sub_one_le_half {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    z ∈ Complex.slitPlane := by
  have h := Complex.mem_slitPlane_of_norm_lt_one
    (show ‖z - 1‖ < 1 by linarith)
  simpa using h

theorem ne_zero_of_norm_sub_one_le_half {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : z ≠ 0 :=
  Complex.slitPlane_ne_zero (mem_slitPlane_of_norm_sub_one_le_half hz)

/-- A conservative constant-two bound for the principal logarithm near one. -/
theorem norm_log_le_two_mul_norm_sub_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖Complex.log z‖ ≤ 2 * ‖z - 1‖ := by
  have h := Complex.norm_log_one_add_half_le_self hz
  have h' : (1 : ℂ) + (z - 1) = z := by ring
  rw [h'] at h
  linarith [norm_nonneg (z - 1)]

/-- The logarithm's first-order remainder has constant-one quadratic control. -/
theorem norm_log_sub_sub_one_le_sq {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖Complex.log z - (z - 1)‖ ≤ ‖z - 1‖ ^ 2 := by
  have h := Complex.norm_log_one_add_sub_self_le (show ‖z - 1‖ < 1 by linarith)
  have h' : (1 : ℂ) + (z - 1) = z := by ring
  rw [h'] at h
  have hinv : (1 - ‖z - 1‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - ‖z - 1‖)]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖z - 1‖)
  exact h.trans (by nlinarith)

/-- Explicit partition constant on the entire sector disk. -/
def interpolationDiskPartitionConstant (K σ₀ : ℝ) : ℝ :=
  interpolationPartitionConstant (2 * K + 1) *
    (1 + interpolationSectorRadius K σ₀ * (1 + K))

/-- Explicit centered log-partition value constant on the sector disk. -/
def interpolationDiskValueConstant (K σ₀ : ℝ) : ℝ :=
  2 * interpolationDiskPartitionConstant K σ₀ +
    (1 + interpolationSectorRadius K σ₀) * (1 + K)

/-- Fixed-parameter threshold on the sum of reverse log deficits. -/
def interpolationDiskDeficitThreshold (K σ₀ : ℝ) : ℝ :=
  1 / (2 * (1 + interpolationDiskPartitionConstant K σ₀))

/-- Cauchy's factor for value plus derivative at the center. -/
def interpolationDiskCauchyConstant (K σ₀ : ℝ) : ℝ :=
  (1 + 2 / interpolationSectorRadius K σ₀) * interpolationDiskValueConstant K σ₀

theorem interpolationPartitionConstant_nonneg {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ interpolationPartitionConstant K := by
  unfold interpolationPartitionConstant interpolationRemainderConstant
  positivity

theorem interpolationDiskPartitionConstant_nonneg {K σ₀ : ℝ}
    (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2) :
    0 ≤ interpolationDiskPartitionConstant K σ₀ := by
  have hD := interpolationPartitionConstant_nonneg (show 0 ≤ 2 * K + 1 by positivity)
  have hR := interpolationSectorRadius_pos hK hcap
  unfold interpolationDiskPartitionConstant
  positivity

theorem interpolationDiskDeficitThreshold_pos {K σ₀ : ℝ}
    (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2) :
    0 < interpolationDiskDeficitThreshold K σ₀ := by
  have hD := interpolationDiskPartitionConstant_nonneg hK hcap
  unfold interpolationDiskDeficitThreshold
  positivity

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Centered radial log-partition, with the actual reverse log-integral deficits. -/
def centeredRadialLogPartition (μ : Measure Ω) (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (θ : ℂ) : ℂ :=
  Complex.log (exponentialIntegral μ (interpolationExponent s σ ℓ) θ) +
    θ * ∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ)

/-- A fixed-parameter deficit threshold supplies uniform partition smallness. -/
theorem radial_partition_small_of_deficit_threshold (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {K σ₀ : ℝ} (hK : 0 ≤ K) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hdeficit : ∑ i ∈ s, logIntegralDeficit μ (ℓ i) ≤
      interpolationDiskDeficitThreshold K σ₀) :
    interpolationDiskPartitionConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
      ∑ i ∈ s, logIntegralDeficit μ (ℓ i) ≤ 1 / 2 := by
  have hD := interpolationDiskPartitionConstant_nonneg hK hcap
  have hj : 0 ≤ ∑ i ∈ s, logIntegralDeficit μ (ℓ i) :=
    Finset.sum_nonneg (fun i hi => logIntegralDeficit_nonneg (hℓ i hi) (hnorm i hi))
  have hm : 0 ≤ ∑ i ∈ s, (σ i).re := Finset.sum_nonneg hre
  have hden : 0 < 2 * (1 + interpolationDiskPartitionConstant K σ₀) := by positivity
  have hbound : (∑ i ∈ s, logIntegralDeficit μ (ℓ i)) *
      (2 * (1 + interpolationDiskPartitionConstant K σ₀)) ≤ 1 := by
    exact (le_div_iff₀ hden).mp hdeficit
  have hDJ : interpolationDiskPartitionConstant K σ₀ *
      ∑ i ∈ s, logIntegralDeficit μ (ℓ i) ≤ 1 / 2 := by nlinarith
  have hmone : ∑ i ∈ s, (σ i).re ≤ 1 := by linarith
  have h := mul_le_mul_of_nonneg_left hmone (mul_nonneg hD hj)
  nlinarith

/-- The partition is uniformly close to one with the original total mass factor. -/
theorem norm_radial_partition_sub_one_le (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {θ : ℂ} {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    ‖exponentialIntegral μ (interpolationExponent s σ ℓ) θ - 1‖ ≤
      interpolationDiskPartitionConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
        ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  have hsum := sum_re_mul_le_enlarged_cap s σ hK hσ₀ hcap hre him hmass hθ
  have hhalf := interpolationSectorCap_lt_half hcap
  have h := norm_partition_interpolationWeight_sub_one_le s (fun i => θ * σ i) ℓ
    hmeas hℓ hnorm (2 * K + 1) (by positivity)
    (fun i hi => re_mul_nonneg_of_sector_disk hK hσ₀ (hre i hi) (him i hi) hθ)
    (fun i hi => im_mul_le_enlarged_sector hK hσ₀ (hre i hi) (him i hi) hθ)
    (by linarith)
  have heq : interpolationWeight s (fun i => θ * σ i) ℓ =
      fun x => Complex.exp (θ * interpolationExponent s σ ℓ x) :=
    funext (interpolationWeight_mul_coefficients s σ ℓ θ)
  rw [heq] at h
  change ‖exponentialIntegral μ (interpolationExponent s σ ℓ) θ - 1‖ ≤ _ at h
  have hj : 0 ≤ ∑ i ∈ s, logIntegralDeficit μ (ℓ i) :=
    Finset.sum_nonneg (fun i hi => logIntegralDeficit_nonneg (hℓ i hi) (hnorm i hi))
  have hD := interpolationPartitionConstant_nonneg (show 0 ≤ 2 * K + 1 by positivity)
  have hfactor := sum_re_mul_le_sector_factor s σ hre him hθ
  calc
    _ ≤ _ := h
    _ ≤ interpolationPartitionConstant (2 * K + 1) *
        ((1 + interpolationSectorRadius K σ₀ * (1 + K)) * ∑ i ∈ s, (σ i).re) *
        ∑ i ∈ s, logIntegralDeficit μ (ℓ i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor hD) hj
    _ = _ := by unfold interpolationDiskPartitionConstant; ring

/-- Uniform value control of the centered radial principal log-partition. -/
theorem norm_centeredRadialLogPartition_le (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {θ : ℂ} {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hsmall : interpolationDiskPartitionConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
      ∑ i ∈ s, logIntegralDeficit μ (ℓ i) ≤ 1 / 2)
    (hθ : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀) :
    ‖centeredRadialLogPartition μ s σ ℓ θ‖ ≤
      interpolationDiskValueConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
        ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  have hZ := norm_radial_partition_sub_one_le s σ ℓ hmeas hℓ hnorm hK hσ₀ hcap hre him hmass hθ
  have hlog := (norm_log_le_two_mul_norm_sub_one (hZ.trans hsmall)).trans
    (mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℝ) ≤ 2))
  have hlinear := norm_sum_mul_logIntegralDeficit_le s σ ℓ hℓ hnorm K hK hre him
  have hθnorm := norm_le_one_add_sector_radius hθ
  have hR := interpolationSectorRadius_pos hK hcap
  have hterm := mul_le_mul hθnorm hlinear (norm_nonneg _) (by positivity :
    0 ≤ 1 + interpolationSectorRadius K σ₀)
  rw [← norm_mul] at hterm
  unfold centeredRadialLogPartition
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hlog hterm
    _ = _ := by unfold interpolationDiskValueConstant; ring

/-- The actual centered radial derivative, with the log branch justified near one. -/
theorem hasDerivAt_centeredRadialLogPartition (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {θ : ℂ} {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hsmall : interpolationDiskPartitionConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
      ∑ i ∈ s, logIntegralDeficit μ (ℓ i) ≤ 1 / 2)
    (hθ : ‖θ - 1‖ < 3 * interpolationSectorRadius K σ₀ / 4) :
    HasDerivAt (centeredRadialLogPartition μ s σ ℓ)
      ((exponentialIntegral μ (interpolationExponent s σ ℓ) θ)⁻¹ *
        (∫ x, interpolationExponent s σ ℓ x *
          Complex.exp (θ * interpolationExponent s σ ℓ x) ∂μ) +
        ∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ)) θ := by
  have hR := interpolationSectorRadius_pos hK hcap
  have hθR : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀ := by linarith
  have hZ := norm_radial_partition_sub_one_le s σ ℓ hmeas hℓ hnorm hK hσ₀ hcap hre him hmass hθR
  have hZd := (hasDerivAt_radial_interpolationIntegral s σ ℓ hmeas hnorm
    hK hσ₀ hcap hre him hmass hθ).2
  have hlog := (Complex.hasDerivAt_log
    (mem_slitPlane_of_norm_sub_one_le_half (hZ.trans hsmall))).comp θ hZd
  have h := hlog.add ((hasDerivAt_id θ).mul_const
    (∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ)))
  simp only [Function.comp_def, one_mul] at h
  (convert h using 1; rfl)

/-- Differentiability holds on an open neighborhood of the Cauchy circle and its interior. -/
theorem differentiableOn_centeredRadialLogPartition (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hsmall : interpolationDiskPartitionConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
      ∑ i ∈ s, logIntegralDeficit μ (ℓ i) ≤ 1 / 2) :
    DifferentiableOn ℂ (centeredRadialLogPartition μ s σ ℓ)
      (Metric.ball 1 (3 * interpolationSectorRadius K σ₀ / 4)) := by
  intro θ hθ
  have hθ' : ‖θ - 1‖ < 3 * interpolationSectorRadius K σ₀ / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hθ
  exact (hasDerivAt_centeredRadialLogPartition s σ ℓ hmeas hℓ hnorm
    hK hσ₀ hcap hre him hmass hsmall hθ').differentiableAt.differentiableWithinAt

/-- Cauchy gives value plus actual radial derivative with only fixed-parameter constants. -/
theorem centeredRadialLogPartition_cauchy_bound (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (hmeas : ∀ i ∈ s, Measurable (ℓ i))
    (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hsmall : interpolationDiskPartitionConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
      ∑ i ∈ s, logIntegralDeficit μ (ℓ i) ≤ 1 / 2) :
    HasDerivAt (centeredRadialLogPartition μ s σ ℓ)
      (deriv (centeredRadialLogPartition μ s σ ℓ) 1) 1 ∧
      ‖centeredRadialLogPartition μ s σ ℓ 1‖ +
        ‖deriv (centeredRadialLogPartition μ s σ ℓ) 1‖ ≤
          interpolationDiskCauchyConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
            ∑ i ∈ s, logIntegralDeficit μ (ℓ i) := by
  have hR := interpolationSectorRadius_pos hK hcap
  have hd := differentiableOn_centeredRadialLogPartition s σ ℓ hmeas hℓ hnorm
    hK hσ₀ hcap hre him hmass hsmall
  have hcenter : ‖(1 : ℂ) - 1‖ < 3 * interpolationSectorRadius K σ₀ / 4 := by
    simpa using (show (0 : ℝ) < 3 * interpolationSectorRadius K σ₀ / 4 by positivity)
  refine ⟨(hasDerivAt_centeredRadialLogPartition s σ ℓ hmeas hℓ hnorm
    hK hσ₀ hcap hre him hmass hsmall hcenter).differentiableAt.hasDerivAt, ?_⟩
  have hdcl := hd.diffContOnCl_ball (c := (1 : ℂ))
    (R := interpolationSectorRadius K σ₀ / 2) (by
      intro θ hθ
      have hnorm : ‖θ - 1‖ ≤ interpolationSectorRadius K σ₀ / 2 := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hθ
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      linarith)
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (show 0 < interpolationSectorRadius K σ₀ / 2 by positivity) hdcl (by
      intro θ hθ
      have hθnorm : ‖θ - 1‖ = interpolationSectorRadius K σ₀ / 2 := by
        simpa only [Metric.mem_sphere, dist_eq_norm] using hθ
      exact norm_centeredRadialLogPartition_le s σ ℓ hmeas hℓ hnorm
        hK hσ₀ hcap hre him hmass hsmall (by rw [hθnorm]; linarith))
  have hvalue := norm_centeredRadialLogPartition_le s σ ℓ hmeas hℓ hnorm
    hK hσ₀ hcap hre him hmass hsmall (by simp; positivity : ‖(1 : ℂ) - 1‖ ≤ _)
  apply (add_le_add hvalue hderiv).trans
  apply le_of_eq
  unfold interpolationDiskCauchyConstant
  field_simp

/-- A fixed small sum of log deficits suffices for the value and radial derivative bounds. -/
theorem centeredRadialLogPartition_cauchy_of_deficit_threshold
    (s : Finset ι) (σ : ι → ℂ) (ℓ : ι → Ω → ℝ)
    (hmeas : ∀ i ∈ s, Measurable (ℓ i)) (hℓ : ∀ i ∈ s, Integrable (ℓ i) μ)
    (hnorm : ∀ i ∈ s, (∫ x, Real.exp (ℓ i x) ∂μ) = 1)
    {K σ₀ : ℝ} (hK : 0 ≤ K) (hσ₀ : 0 ≤ σ₀) (hcap : σ₀ < 1 / 2)
    (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hmass : ∑ i ∈ s, (σ i).re ≤ σ₀)
    (hdeficit : ∑ i ∈ s, logIntegralDeficit μ (ℓ i) ≤
      interpolationDiskDeficitThreshold K σ₀) :
    HasDerivAt (centeredRadialLogPartition μ s σ ℓ)
      (deriv (centeredRadialLogPartition μ s σ ℓ) 1) 1 ∧
      ‖centeredRadialLogPartition μ s σ ℓ 1‖ +
        ‖deriv (centeredRadialLogPartition μ s σ ℓ) 1‖ ≤
          interpolationDiskCauchyConstant K σ₀ * (∑ i ∈ s, (σ i).re) *
            ∑ i ∈ s, logIntegralDeficit μ (ℓ i) :=
  centeredRadialLogPartition_cauchy_bound s σ ℓ hmeas hℓ hnorm hK hσ₀ hcap hre him hmass
    (radial_partition_small_of_deficit_threshold s σ ℓ hℓ hnorm hK hcap hre hmass hdeficit)

/-- The zero-mass coefficient vector gives exactly the zero function globally. -/
theorem centeredRadialLogPartition_of_zero_mass (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (K : ℝ) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hzero : ∑ i ∈ s, (σ i).re = 0) :
    centeredRadialLogPartition μ s σ ℓ = fun _ => 0 := by
  have hα := (Finset.sum_eq_zero_iff_of_nonneg hre).mp hzero
  have hσ (i : ι) (hi : i ∈ s) : σ i = 0 := sector_coefficient_eq_zero (hα i hi) (him i hi)
  have hexp : interpolationExponent s σ ℓ = fun _ => 0 := by
    funext x
    exact Finset.sum_eq_zero (fun i hi => by rw [hσ i hi]; simp)
  have hlin : (∑ i ∈ s, σ i * (logIntegralDeficit μ (ℓ i) : ℂ)) = 0 :=
    Finset.sum_eq_zero (fun i hi => by rw [hσ i hi]; simp)
  funext θ
  simp [centeredRadialLogPartition, exponentialIntegral, hexp, hlin]

/-- In the zero-mass case the derivative exists everywhere and is exactly zero. -/
theorem hasDerivAt_centeredRadialLogPartition_of_zero_mass (s : Finset ι) (σ : ι → ℂ)
    (ℓ : ι → Ω → ℝ) (K : ℝ) (hre : ∀ i ∈ s, 0 ≤ (σ i).re)
    (him : ∀ i ∈ s, |(σ i).im| ≤ K * (σ i).re)
    (hzero : ∑ i ∈ s, (σ i).re = 0) (θ : ℂ) :
    HasDerivAt (centeredRadialLogPartition μ s σ ℓ) 0 θ := by
  rw [centeredRadialLogPartition_of_zero_mass s σ ℓ K hre him hzero]
  exact hasDerivAt_const θ 0

end SqrtDiffusion.Posterior
