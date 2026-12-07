import SqrtDiffusion.Posterior.GaussianTiltQuotient

/-! # Bounded scalar Gaussian tilt estimates with explicit constants -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The four L² bounds follow from the actual Frobenius matrix and fixed anchor weight. -/
theorem bounded_anchor_parity_l2 (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t ^ 2)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (f : Ω → ℝ)
    (hUmeas : Measurable U) (hfmeas : Measurable f)
    (R A L : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hfbound : ∀ᵐ ω ∂μ, |f ω| ≤ A) (hcenter : ∫ ω, f ω ∂μ = 0)
    (hasmall : a * R ^ 2 ≤ 1 / 2) (htsmall : t ^ 2 * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    eLpNorm (gaussianWeightedEvenNumerator μ t
      (fun ω => f ω * Real.exp (a * ⟪β, U ω⟫)) U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (3 * A * t ^ 2 * L) ∧
    eLpNorm (gaussianWeightedOddNumerator μ t
      (fun ω => f ω * Real.exp (a * ⟪β, U ω⟫)) U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (3 * A * Real.sqrt (t ^ 2 * L)) ∧
    eLpNorm (gaussianWeightedEvenNumerator μ t
      (fun ω => Real.exp (a * ⟪β, U ω⟫)) U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤ 3 ∧
    eLpNorm (gaussianWeightedOddNumerator μ t
      (fun ω => Real.exp (a * ⟪β, U ω⟫)) U) 2 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (3 * Real.sqrt (t ^ 2 * L)) := by
  let w := fun ω => Real.exp (a * ⟪β, U ω⟫)
  let wf := fun ω => f ω * w ω
  have hwmeas : Measurable w := by dsimp [w]; fun_prop
  have hwfmeas : Measurable wf := by dsimp [wf]; fun_prop
  have hw := ae_anchorWeight_le_two a ha β U R L hR hLR hβ hUbound hasmall
  have hwf : ∀ᵐ ω ∂μ, |wf ω| ≤ 2 * A := by
    filter_upwards [hfbound, hw] with ω hf hw
    dsimp [wf, w]
    rw [abs_mul]
    nlinarith [mul_le_mul hf hw (abs_nonneg _) hA]
  have hNe := memLp_two_bounded_gaussianWeightedEvenNumerator t U wf hUmeas hwfmeas R (2 * A)
    hR (by positivity) hUbound hwf
  have hNo := memLp_two_bounded_gaussianWeightedOddNumerator t U wf hUmeas hwfmeas R (2 * A)
    hR (by positivity) hUbound hwf
  have hZe := memLp_two_bounded_gaussianWeightedEvenNumerator t U w hUmeas hwmeas R 2
    hR (by norm_num) hUbound hw
  have hZo := memLp_two_bounded_gaussianWeightedOddNumerator t U w hUmeas hwmeas R 2
    hR (by norm_num) hUbound hw
  have hsqrt : Real.sqrt (t ^ 2 * L) ^ 2 = t ^ 2 * L := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply eLpNorm_two_le_of_integral_sq_le_real _ hNe _ (by positivity)
    have h := integral_sq_anchorEvenObservable_le a t ha hat β U f hUmeas hfmeas
      R A L hR hA hL hLR hβ hUbound hfbound hcenter hasmall htsmall hcov
    nlinarith [sq_nonneg A, sq_nonneg t, sq_nonneg L]
  · apply eLpNorm_two_le_of_integral_sq_le_real _ hNo _ (by positivity)
    have h := integral_sq_anchorOddObservable_le a t ha β U f hUmeas hfmeas
      R A L hR hA hL hLR hβ hUbound hfbound hasmall htsmall hcov
    have heq : (3 * A * Real.sqrt (t ^ 2 * L)) ^ 2 = 9 * A ^ 2 * t ^ 2 * L := by
      calc
        _ = 9 * A ^ 2 * Real.sqrt (t ^ 2 * L) ^ 2 := by ring
        _ = _ := by rw [hsqrt]; ring
    rw [heq]
    nlinarith [mul_nonneg (sq_nonneg A) (mul_nonneg (sq_nonneg t) hL)]
  · have h := eLpNorm_two_le_of_integral_sq_le_real _ hZe 3 (by norm_num) (by
      have h := integral_sq_anchorEvenPartition_le a t ha β U hUmeas
        R L hR hL hLR hβ hUbound hasmall htsmall hcov
      norm_num at h ⊢
      linarith)
    simpa only [ENNReal.ofReal_ofNat] using h
  · apply eLpNorm_two_le_of_integral_sq_le_real _ hZo _ (by positivity)
    have h := integral_sq_anchorOddPartition_le a t ha β U hUmeas
      R L hR hL hLR hβ hUbound hasmall htsmall hcov
    have heq : (3 * Real.sqrt (t ^ 2 * L)) ^ 2 = 9 * t ^ 2 * L := by
      calc
        _ = 9 * Real.sqrt (t ^ 2 * L) ^ 2 := by ring
        _ = _ := by rw [hsqrt]; ring
    rw [heq]
    nlinarith [mul_nonneg (sq_nonneg t) hL]

/-- Scalar even quotient estimate using actual Gaussian transfer at doubled exponent. -/
theorem bounded_gaussianTilt_even_scalar_transfer (a t s ρ p : ℝ)
    (ha : 0 ≤ a) (has : a ≤ s ^ 2) (hp : 2 ≤ p) (hρ : |ρ| ≤ 1)
    (hρp : (2 * p - 1) * ρ ^ 2 ≤ 1) (hsρ : s * ρ = t)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (f : Ω → ℝ)
    (hUmeas : Measurable U) (hfmeas : Measurable f)
    (R A L : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hUcenter : ∫ ω, U ω ∂μ = 0)
    (hfbound : ∀ᵐ ω ∂μ, |f ω| ≤ A) (hfcenter : ∫ ω, f ω ∂μ = 0)
    (hasmall : a * R ^ 2 ≤ 1 / 2) (hssmall : s ^ 2 * R ^ 2 ≤ 1)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (gaussianEvenPart (fun g => gaussianWeightedNumerator μ t
      (fun ω => f ω * Real.exp (a * ⟪β, U ω⟫)) U g /
        gaussianTiltPartition μ a t β U g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianEvenPart (fun g => gaussianWeightedNumerator μ t
      (fun ω => f ω * Real.exp (a * ⟪β, U ω⟫)) U g /
        gaussianTiltPartition μ a t β U g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (72 * A * s ^ 2 * L) := by
  let w := fun ω => Real.exp (a * ⟪β, U ω⟫)
  let wf := fun ω => f ω * w ω
  let N := gaussianWeightedNumerator μ t wf U
  let Z := gaussianWeightedNumerator μ t w U
  have hwmeas : Measurable w := by dsimp [w]; fun_prop
  have hwfmeas : Measurable wf := by dsimp [wf]; fun_prop
  have hw := ae_anchorWeight_le_two a ha β U R L hR hLR hβ hUbound hasmall
  have hwf : ∀ᵐ ω ∂μ, |wf ω| ≤ 2 * A := by
    filter_upwards [hfbound, hw] with ω hf hw
    dsimp [wf, w]
    rw [abs_mul]
    nlinarith [mul_le_mul hf hw (abs_nonneg _) hA]
  have hbounds := bounded_anchor_parity_l2 a s ha has β U f hUmeas hfmeas
    R A L hR hA hL hLR hβ hUbound hfbound hfcenter hasmall hssmall hcov
  have hNe := gaussianEvenNumerator_hypercontractive s ρ (2 * p) (by linarith) hρ hρp
    U wf hUmeas hwfmeas R (2 * A) hR (by positivity) hUbound hwf
  have hNo := gaussianOddNumerator_hypercontractive s ρ (2 * p) (by linarith) hρ hρp
    U wf hUmeas hwfmeas R (2 * A) hR (by positivity) hUbound hwf
  have hZe := gaussianEvenNumerator_hypercontractive s ρ (2 * p) (by linarith) hρ hρp
    U w hUmeas hwmeas R 2 hR (by norm_num) hUbound hw
  have hZo := gaussianOddNumerator_hypercontractive s ρ (2 * p) (by linarith) hρ hρp
    U w hUmeas hwmeas R 2 hR (by norm_num) hUbound hw
  rw [hsρ] at hNe hNo hZe hZo
  have heN : gaussianWeightedEvenNumerator μ t wf U = gaussianEvenPart N := by
    funext g
    exact gaussianWeightedEvenNumerator_eq_evenPart t g U wf hUmeas hwfmeas R (2 * A)
      hR (by positivity) hUbound hwf
  have hoN : gaussianWeightedOddNumerator μ t wf U = gaussianOddPart N := by
    funext g
    exact gaussianWeightedOddNumerator_eq_oddPart t g U wf hUmeas hwfmeas R (2 * A)
      hR (by positivity) hUbound hwf
  have heZ : gaussianWeightedEvenNumerator μ t w U = gaussianEvenPart Z := by
    funext g
    exact gaussianWeightedEvenNumerator_eq_evenPart t g U w hUmeas hwmeas R 2
      hR (by norm_num) hUbound hw
  have hoZ : gaussianWeightedOddNumerator μ t w U = gaussianOddPart Z := by
    funext g
    exact gaussianWeightedOddNumerator_eq_oddPart t g U w hUmeas hwmeas R 2
      hR (by norm_num) hUbound hw
  rw [heN] at hNe
  rw [hoN] at hNo
  rw [heZ] at hZe
  rw [hoZ] at hZo
  have hNebound := hNe.2.trans hbounds.1
  have hNobound := hNo.2.trans hbounds.2.1
  have hZebound := hZe.2.trans hbounds.2.2.1
  have hZobound := hZo.2.trans hbounds.2.2.2
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have htsmall : t ^ 2 * R ^ 2 ≤ 1 := by
    rw [← hsρ, mul_pow]
    have h := mul_le_mul_of_nonneg_left hρsq (by positivity : 0 ≤ s ^ 2 * R ^ 2)
    nlinarith
  have hZlower : ∀ g, (1 / 2 : ℝ) ≤ Z g := fun g =>
    gaussianTiltPartition_lower_half a t β U g hUmeas R hR hUbound hUcenter htsmall
  have : (ENNReal.ofReal (2 * p)).HolderTriple (ENNReal.ofReal (2 * p)) (ENNReal.ofReal p) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < 2 * p),
      ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < p),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have h := eLpNorm_gaussianEvenPart_div_le N Z (ENNReal.ofReal p) (ENNReal.ofReal (2 * p))
    (by simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith))
    (measurable_gaussianWeightedNumerator t U wf hUmeas hwfmeas)
    (measurable_gaussianWeightedNumerator t U w hUmeas hwmeas) hZlower
    hNe.1 hNo.1 hZe.1 hZo.1
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ 4 * (ENNReal.ofReal (3 * A * s ^ 2 * L) * 3 +
        ENNReal.ofReal (3 * A * Real.sqrt (s ^ 2 * L)) *
        ENNReal.ofReal (3 * Real.sqrt (s ^ 2 * L))) := by gcongr
    _ = ENNReal.ofReal (72 * A * s ^ 2 * L) := by
      rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_ofNat (n := 3)]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      calc
        _ = 36 * A * s ^ 2 * L + 36 * A * Real.sqrt (s ^ 2 * L) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]; ring

/-- The concrete bounded scalar quotient bound at free moment order `p≥2`.

Its original anchor coefficient is `t²`; amplification changes only the
Gaussian amplitude. The covariance input is the actual signal matrix.
-/
theorem bounded_gaussianTilt_even_scalar (t p : ℝ) (hp : 2 ≤ p)
    (β : EuclideanSpace ℝ ι) (U : Ω → EuclideanSpace ℝ ι) (f : Ω → ℝ)
    (hUmeas : Measurable U) (hfmeas : Measurable f)
    (R A L : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hL : 0 ≤ L) (hLR : L ≤ R ^ 2)
    (hβ : ‖β‖ ^ 2 ≤ L) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R)
    (hUcenter : ∫ ω, U ω ∂μ = 0)
    (hfbound : ∀ᵐ ω ∂μ, |f ω| ≤ A) (hfcenter : ∫ ω, f ω ∂μ = 0)
    (hsmall : t ^ 2 * p * R ^ 2 ≤ 1 / 2)
    (hcov : frobeniusSq (secondMomentMatrix (μ := μ) U) ≤ L ^ 2) :
    MemLp (gaussianEvenPart (fun g => gaussianWeightedNumerator μ t
      (fun ω => f ω * Real.exp (t ^ 2 * ⟪β, U ω⟫)) U g /
        gaussianTiltPartition μ (t ^ 2) t β U g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
    eLpNorm (gaussianEvenPart (fun g => gaussianWeightedNumerator μ t
      (fun ω => f ω * Real.exp (t ^ 2 * ⟪β, U ω⟫)) U g /
        gaussianTiltPartition μ (t ^ 2) t β U g)) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ENNReal.ofReal (144 * t ^ 2 * p * A * L) := by
  let s := t * Real.sqrt (2 * p - 1)
  let ρ := (Real.sqrt (2 * p - 1))⁻¹
  have hq : 0 < 2 * p - 1 := by linarith
  have hroot : 0 < Real.sqrt (2 * p - 1) := Real.sqrt_pos.2 hq
  have hρ : |ρ| ≤ 1 := by
    dsimp [ρ]
    rw [abs_of_pos (inv_pos.2 hroot)]
    exact (inv_le_one₀ hroot).2 (Real.one_le_sqrt.2 (by linarith))
  have hρp : (2 * p - 1) * ρ ^ 2 ≤ 1 := by
    dsimp [ρ]
    rw [inv_pow, Real.sq_sqrt hq.le, mul_inv_cancel₀ hq.ne']
  have hsρ : s * ρ = t := by
    dsimp [s, ρ]
    rw [mul_assoc, mul_inv_cancel₀ hroot.ne', mul_one]
  have hssq : s ^ 2 = t ^ 2 * (2 * p - 1) := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt hq.le]
  have has : t ^ 2 ≤ s ^ 2 := by
    rw [hssq]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * p - 1 by linarith) (sq_nonneg t)]
  have hasmall : t ^ 2 * R ^ 2 ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ p by linarith)
      (by positivity : 0 ≤ t ^ 2 * R ^ 2)
    nlinarith
  have hssmall : s ^ 2 * R ^ 2 ≤ 1 := by
    rw [hssq]
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg R)]
  have h := bounded_gaussianTilt_even_scalar_transfer (t ^ 2) t s ρ p (sq_nonneg t) has hp hρ hρp hsρ
    β U f hUmeas hfmeas R A L hR hA hL hLR hβ hUbound hUcenter hfbound hfcenter hasmall hssmall hcov
  refine ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [hssq]
  nlinarith [mul_nonneg (mul_nonneg hA (sq_nonneg t)) hL]

end SqrtDiffusion.Posterior
