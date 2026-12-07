import SqrtDiffusion.Posterior.ExponentialMoments
import SqrtDiffusion.Posterior.NormalizedTilt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantitative local exponential perturbations

Generic exponential-moment consequences with explicit numerical constants.
The concrete posterior exponent, analyticity, and covariance estimates are
separate obligations; none is assumed under the name of a source theorem here.
-/

noncomputable section

open MeasureTheory

namespace SqrtDiffusion.Posterior

/-- Fixed positive Young slack, independent of whether the perturbation coefficients vanish. -/
def localTiltSlack (K : ℝ) : ℝ := 1 / (64 * K)

/-- Tail slack chosen so that the larger exponential has coefficient exactly one. -/
def localTiltTailSlack (A K : ℝ) : ℝ := (1 - (2 * A + localTiltSlack K)) / 2

/-- Quantitative margins used by the local threshold split. -/
theorem localTilt_parameter_margins {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 1 ≤ K) (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) :
    0 < localTiltSlack K ∧
      1 / 4 ≤ localTiltTailSlack A K ∧
      (2 * A + localTiltSlack K) * (4 * K) ≤ 1 ∧
      K - localTiltTailSlack A K * (4 * K) ≤ 0 ∧
      B ^ 2 / localTiltSlack K ≤ 1 ∧
      (2 * A + localTiltSlack K) + 2 * localTiltTailSlack A K = 1 := by
  have hKpos : 0 < K := by linarith
  have ha : 0 < localTiltSlack K := by unfold localTiltSlack; positivity
  have haK : localTiltSlack K * K = 1 / 64 := by
    unfold localTiltSlack
    field_simp
  have hAK : A * K ≤ 1 / 64 := by
    have h := mul_nonneg hB (Real.sqrt_nonneg K)
    linarith
  have hBS : B * Real.sqrt K ≤ 1 / 64 := by
    have h := mul_nonneg hA hKpos.le
    linarith
  have hb : 0 ≤ 2 * A + localTiltSlack K := by positivity
  have hbK : (2 * A + localTiltSlack K) * K ≤ 3 / 64 := by nlinarith
  have hbsmall : 2 * A + localTiltSlack K ≤ 3 / 64 := by nlinarith
  have hd : 1 / 4 ≤ localTiltTailSlack A K := by
    unfold localTiltTailSlack
    linarith
  have hbR : (2 * A + localTiltSlack K) * (4 * K) ≤ 1 := by nlinarith
  have hdR : K - localTiltTailSlack A K * (4 * K) ≤ 0 := by nlinarith
  have hB2 : B ^ 2 * K ≤ 1 / 4096 := by
    have h := pow_le_pow_left₀ (mul_nonneg hB (Real.sqrt_nonneg K)) hBS 2
    rw [mul_pow, Real.sq_sqrt hKpos.le] at h
    norm_num at h
    exact h
  have hBdiv : B ^ 2 / localTiltSlack K = 64 * (B ^ 2 * K) := by
    unfold localTiltSlack
    field_simp
  refine ⟨ha, hd, hbR, hdR, ?_, ?_⟩
  · rw [hBdiv]
    nlinarith
  · unfold localTiltTailSlack
    ring

/-- Explicit numerical bounds for the two split moments and the Gaussian/Young factor. -/
theorem localTilt_split_numerical_bounds {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 1 ≤ K) (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) :
    ((4 * K) ^ 2 * Real.exp ((2 * A + localTiltSlack K) * (4 * K)) +
      momentFactor 2 (localTiltTailSlack A K) *
        Real.exp (K - localTiltTailSlack A K * (4 * K))) ≤ 112 * K ^ 2 ∧
      ((4 * K) * Real.exp ((2 * A + localTiltSlack K) * (4 * K)) +
        momentFactor 1 (localTiltTailSlack A K) *
          Real.exp (K - localTiltTailSlack A K * (4 * K))) ≤ 16 * K ∧
      2 * Real.exp (B ^ 2 / localTiltSlack K) ≤ 6 := by
  obtain ⟨ha, hd, hbR, hdR, hBdiv, hidentity⟩ := localTilt_parameter_margins hA hB hK hsmall
  have hdpos : 0 < localTiltTailSlack A K := by linarith
  have heR : Real.exp ((2 * A + localTiltSlack K) * (4 * K)) ≤ 3 :=
    (Real.exp_le_exp.mpr hbR).trans Real.exp_one_lt_three.le
  have hedR : Real.exp (K - localTiltTailSlack A K * (4 * K)) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr hdR
  have hmf1 : momentFactor 1 (localTiltTailSlack A K) ≤ 4 := by
    simp only [momentFactor, Real.rpow_one]
    exact (div_le_iff₀ hdpos).mpr (by linarith)
  have hratio : 2 / localTiltTailSlack A K ≤ 8 :=
    (div_le_iff₀ hdpos).mpr (by linarith)
  have hmf2 : momentFactor 2 (localTiltTailSlack A K) ≤ 64 := by
    simp only [momentFactor, Real.rpow_two]
    have h := pow_le_pow_left₀ (div_nonneg (by norm_num) hdpos.le) hratio 2
    norm_num at h ⊢
    exact h
  have htail1 : momentFactor 1 (localTiltTailSlack A K) *
      Real.exp (K - localTiltTailSlack A K * (4 * K)) ≤ 4 :=
    (mul_le_mul_of_nonneg_left hedR (momentFactor_nonneg (by norm_num) hdpos)).trans
      (by simpa using hmf1)
  have htail2 : momentFactor 2 (localTiltTailSlack A K) *
      Real.exp (K - localTiltTailSlack A K * (4 * K)) ≤ 64 :=
    (mul_le_mul_of_nonneg_left hedR (momentFactor_nonneg (by norm_num) hdpos)).trans
      (by simpa using hmf2)
  refine ⟨?_, ?_, ?_⟩
  · have hhead := mul_le_mul_of_nonneg_left heR (sq_nonneg (4 * K))
    nlinarith [sq_nonneg (K - 1)]
  · have hhead := mul_le_mul_of_nonneg_left heR (by linarith : 0 ≤ 4 * K)
    linarith
  · have he := (Real.exp_le_exp.mpr hBdiv).trans Real.exp_one_lt_three.le
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Θ : Ω → ℝ} {Φ : Ω → ℂ}

omit [IsProbabilityMeasure μ] in
/-- The local exponential perturbation is genuinely L² under the normalized moment condition. -/
theorem memLp_cexp_sub_one_local (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    (hΦm : Measurable Φ) {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) :
    MemLp (fun x => Complex.exp (Φ x) - 1) 2 μ := by
  obtain ⟨ha, hd, hbR, hdR, hBdiv, hidentity⟩ := localTilt_parameter_margins hA hB hK hsmall
  apply memLp_cexp_sub_one_of_mixed hΘm hΘ hΦm ha
    (a := localTiltSlack K) (d := 2 * localTiltTailSlack A K) (by linarith) hΦ
  simpa only [hidentity, one_mul] using hexp

/-- Explicit local L² perturbation with the two source scales kept separate. -/
theorem integral_sq_norm_cexp_sub_one_le_local (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    (hΦm : Measurable Φ) {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hmoment : (∫ x, Real.exp (Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) :
    (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤ 1024 * (A ^ 2 * K ^ 2 + B ^ 2 * K) := by
  obtain ⟨ha, hd, hbR, hdR, hBdiv, hidentity⟩ := localTilt_parameter_margins hA hB hK hsmall
  have hexp' : Integrable (fun x => Real.exp
      (((2 * A + localTiltSlack K) + 2 * localTiltTailSlack A K) * Θ x)) μ := by
    simpa only [hidentity, one_mul] using hexp
  have hmoment' : (∫ x, Real.exp
      (((2 * A + localTiltSlack K) + 2 * localTiltTailSlack A K) * Θ x) ∂μ) ≤ Real.exp K := by
    simpa only [hidentity, one_mul] using hmoment
  have hsplit := integral_sq_norm_cexp_sub_one_le_split hΘm hΘ hΦm hA ha
    (d := localTiltTailSlack A K) (R := 4 * K) (by linarith) (by linarith) hΦ hexp' hmoment'
  obtain ⟨hq, hl, hp⟩ := localTilt_split_numerical_bounds hA hB hK hsmall
  have hnonneg : 0 ≤ A ^ 2 * (112 * K ^ 2) + B ^ 2 * (16 * K) := by positivity
  calc
    _ ≤ _ := hsplit
    _ ≤ (2 * Real.exp (B ^ 2 / localTiltSlack K)) *
        (A ^ 2 * (112 * K ^ 2) + B ^ 2 * (16 * K)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hl (sq_nonneg _))) (by positivity)
    _ ≤ 6 * (A ^ 2 * (112 * K ^ 2) + B ^ 2 * (16 * K)) :=
      mul_le_mul_of_nonneg_right hp hnonneg
    _ ≤ 1024 * (A ^ 2 * K ^ 2 + B ^ 2 * K) := by
      nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg K),
        mul_nonneg (sq_nonneg B) (by linarith : 0 ≤ K)]

/-- The separate time and spatial quadratic scales fit inside the combined scale. -/
theorem localTilt_quadratic_scale_le {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 ≤ K) :
    A ^ 2 * K ^ 2 + B ^ 2 * K ≤ (A * K + B * Real.sqrt K) ^ 2 := by
  have hBsq : (B * Real.sqrt K) ^ 2 = B ^ 2 * K := by rw [mul_pow, Real.sq_sqrt hK]
  have hcross := mul_nonneg (mul_nonneg hA hK) (mul_nonneg hB (Real.sqrt_nonneg K))
  nlinarith

/-- The chosen numerical smallness condition makes the squared L² perturbation at most one quarter. -/
theorem integral_sq_norm_cexp_sub_one_local_le_quarter
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hmoment : (∫ x, Real.exp (Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) :
    (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤ 1 / 4 := by
  have hI := integral_sq_norm_cexp_sub_one_le_local hΘm hΘ hΦm hA hB hK hΦ hexp hmoment hsmall
  have hscale := localTilt_quadratic_scale_le hA hB (by linarith : 0 ≤ K)
  have hS : 0 ≤ A * K + B * Real.sqrt K := by positivity
  have hsq := pow_le_pow_left₀ hS hsmall 2
  norm_num at hsq
  nlinarith

/-- The square-root perturbation bound used in normalized centered means. -/
theorem sqrt_integral_sq_norm_cexp_sub_one_le_local
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hmoment : (∫ x, Real.exp (Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) :
    Real.sqrt (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤
      32 * (A * K + B * Real.sqrt K) := by
  have hI := integral_sq_norm_cexp_sub_one_le_local hΘm hΘ hΦm hA hB hK hΦ hexp hmoment hsmall
  have hscale := localTilt_quadratic_scale_le hA hB (by linarith : 0 ≤ K)
  apply (Real.sqrt_le_left (by positivity : 0 ≤ 32 * (A * K + B * Real.sqrt K))).mpr
  nlinarith

/-- Normalization of the actual local exponential weight after derived integrability and nonvanishing. -/
theorem localTilt_partition_control
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hmoment : (∫ x, Real.exp (Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) :
    Integrable (fun x => Complex.exp (Φ x)) μ ∧
      1 / 2 ≤ ‖partition μ (fun x => Complex.exp (Φ x))‖ ∧
      partition μ (fun x => Complex.exp (Φ x)) ≠ 0 ∧
      (∫ x, normalizedDensity μ (fun y => Complex.exp (Φ y)) x ∂μ) = 1 := by
  have hL2 := memLp_cexp_sub_one_local hΘm hΘ hΦm hA hB hK hΦ hexp hsmall
  have hI := integral_sq_norm_cexp_sub_one_local_le_quarter hΘm hΘ hΦm hA hB hK hΦ hexp hmoment hsmall
  have hsqrt : Real.sqrt (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; exact hI)
  have hZ := partition_ne_zero_of_memLp_two hL2 hsqrt
  exact ⟨integrable_of_memLp_sub_one hL2, half_le_norm_partition_of_memLp_two hL2 hsqrt,
    hZ, integral_normalizedDensity hZ⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] {U : Ω → E}

/-- A centered complex observable inherits the quantitative local tilted-mean bound. -/
theorem norm_integral_centered_localTilt_le
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hmoment : (∫ x, Real.exp (Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64)
    (hU : MemLp U 2 μ) (hcenter : (∫ x, U x ∂μ) = 0) :
    ‖∫ x, normalizedDensity μ (fun y => Complex.exp (Φ y)) x • U x ∂μ‖ ≤
      64 * (A * K + B * Real.sqrt K) * Real.sqrt (∫ x, ‖U x‖ ^ 2 ∂μ) := by
  have hL2 := memLp_cexp_sub_one_local hΘm hΘ hΦm hA hB hK hΦ hexp hsmall
  have hI := integral_sq_norm_cexp_sub_one_local_le_quarter hΘm hΘ hΦm hA hB hK hΦ hexp hmoment hsmall
  have hsqrt : Real.sqrt (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; exact hI)
  have hδ := (integral_norm_sub_one_le_sqrt hL2).trans hsqrt
  have hmean := norm_integral_centered_normalizedDensity_smul_le_sqrt hL2 hU hcenter hδ
  have hscale := sqrt_integral_sq_norm_cexp_sub_one_le_local
    hΘm hΘ hΦm hA hB hK hΦ hexp hmoment hsmall
  calc
    _ ≤ _ := hmean
    _ ≤ 2 * ((32 * (A * K + B * Real.sqrt K)) *
        Real.sqrt (∫ x, ‖U x‖ ^ 2 ∂μ)) := by
      gcongr
    _ = _ := by ring

omit [MeasurableSpace Ω] in
/-- Positive scaling preserves exactly the mixed exponent bound. -/
theorem localTilt_scaled_exponent_bound {A B c : ℝ} (hc : 0 < c)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x)) :
    ∀ x, ‖Φ x‖ ≤ (A / c) * (c * Θ x) +
      (B / Real.sqrt c) * Real.sqrt (c * Θ x) := by
  intro x
  have hcroot : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have heq : (A / c) * (c * Θ x) + (B / Real.sqrt c) * Real.sqrt (c * Θ x) =
      A * Θ x + B * Real.sqrt (Θ x) := by
    rw [Real.sqrt_mul hc.le]
    field_simp
  rw [heq]
  exact hΦ x

omit [IsProbabilityMeasure μ] in
/-- The genuine L² membership adapter for an exponential coefficient `c>0`. -/
theorem memLp_cexp_sub_one_local_scaled (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    (hΦm : Measurable Φ) {A B K c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 1 ≤ K) (hc : 0 < c)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (c * Θ x)) μ)
    (hsmall : (A / c) * K + (B / Real.sqrt c) * Real.sqrt K ≤ 1 / 64) :
    MemLp (fun x => Complex.exp (Φ x) - 1) 2 μ :=
  memLp_cexp_sub_one_local (measurable_const.mul hΘm)
    (fun x => mul_nonneg hc.le (hΘ x)) hΦm
    (div_nonneg hA hc.le) (div_nonneg hB (Real.sqrt_nonneg c)) hK
    (localTilt_scaled_exponent_bound hc hΦ) hexp hsmall

/-- Restoring `c` gives the explicit time and spatial scales without dividing by `A` or `B`. -/
theorem integral_sq_norm_cexp_sub_one_le_local_scaled
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) (hc : 0 < c)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (c * Θ x)) μ)
    (hmoment : (∫ x, Real.exp (c * Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : (A / c) * K + (B / Real.sqrt c) * Real.sqrt K ≤ 1 / 64) :
    (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤
      1024 * (A ^ 2 * K ^ 2 / c ^ 2 + B ^ 2 * K / c) := by
  have h := integral_sq_norm_cexp_sub_one_le_local (measurable_const.mul hΘm)
    (fun x => mul_nonneg hc.le (hΘ x)) hΦm
    (div_nonneg hA hc.le) (div_nonneg hB (Real.sqrt_nonneg c)) hK
    (localTilt_scaled_exponent_bound hc hΦ) hexp hmoment hsmall
  have heq : (A / c) ^ 2 * K ^ 2 + (B / Real.sqrt c) ^ 2 * K =
      A ^ 2 * K ^ 2 / c ^ 2 + B ^ 2 * K / c := by
    rw [div_pow, div_pow, Real.sq_sqrt hc.le]
    ring
  rw [heq] at h
  exact h

/-- Actual normalized density control with a general exponential coefficient. -/
theorem localTilt_partition_control_scaled
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) (hc : 0 < c)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (c * Θ x)) μ)
    (hmoment : (∫ x, Real.exp (c * Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : (A / c) * K + (B / Real.sqrt c) * Real.sqrt K ≤ 1 / 64) :
    Integrable (fun x => Complex.exp (Φ x)) μ ∧
      1 / 2 ≤ ‖partition μ (fun x => Complex.exp (Φ x))‖ ∧
      partition μ (fun x => Complex.exp (Φ x)) ≠ 0 ∧
      (∫ x, normalizedDensity μ (fun y => Complex.exp (Φ y)) x ∂μ) = 1 :=
  localTilt_partition_control (measurable_const.mul hΘm)
    (fun x => mul_nonneg hc.le (hΘ x)) hΦm
    (div_nonneg hA hc.le) (div_nonneg hB (Real.sqrt_nonneg c)) hK
    (localTilt_scaled_exponent_bound hc hΦ) hexp hmoment hsmall

/-- Centered local mean estimate at the source's original exponential coefficient. -/
theorem norm_integral_centered_localTilt_le_scaled
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) (hc : 0 < c)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (c * Θ x)) μ)
    (hmoment : (∫ x, Real.exp (c * Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : (A / c) * K + (B / Real.sqrt c) * Real.sqrt K ≤ 1 / 64)
    (hU : MemLp U 2 μ) (hcenter : (∫ x, U x ∂μ) = 0) :
    ‖∫ x, normalizedDensity μ (fun y => Complex.exp (Φ y)) x • U x ∂μ‖ ≤
      64 * ((A / c) * K + (B / Real.sqrt c) * Real.sqrt K) *
        Real.sqrt (∫ x, ‖U x‖ ^ 2 ∂μ) :=
  norm_integral_centered_localTilt_le (measurable_const.mul hΘm)
    (fun x => mul_nonneg hc.le (hΘ x)) hΦm
    (div_nonneg hA hc.le) (div_nonneg hB (Real.sqrt_nonneg c)) hK
    (localTilt_scaled_exponent_bound hc hΦ) hexp hmoment hsmall hU hcenter

variable {ι : Type*} [Fintype ι]

/-- Norm-preserving real linear complexification of a finite real Euclidean vector. -/
def realEuclideanComplexification : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toLinearMap :=
    { toFun := fun u => WithLp.toLp 2 (fun i => (u i : ℂ))
      map_add' := by intro u v; ext i; simp
      map_smul' := by intro a u; ext i; simp }
  norm_map' := by
    intro u
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Complex.norm_real, Real.norm_eq_abs]

omit [IsProbabilityMeasure μ] in
/-- Norm preservation transfers genuine L² membership from the real signal. -/
theorem memLp_realEuclideanComplexification {V : Ω → EuclideanSpace ℝ ι}
    (hV : MemLp V 2 μ) :
    MemLp (fun x => realEuclideanComplexification (V x)) 2 μ := by
  have hmeas := realEuclideanComplexification.continuous.comp_aestronglyMeasurable
    hV.aestronglyMeasurable
  exact hV.congr_norm hmeas (Filter.Eventually.of_forall
    (fun x => (realEuclideanComplexification.norm_map (V x)).symm))

omit [IsProbabilityMeasure μ] in
/-- Real complexification commutes with a genuine vector integral. -/
theorem integral_realEuclideanComplexification {V : Ω → EuclideanSpace ℝ ι}
    (hV : Integrable V μ) :
    (∫ x, realEuclideanComplexification (V x) ∂μ) =
      realEuclideanComplexification (∫ x, V x ∂μ) :=
  realEuclideanComplexification.toContinuousLinearMap.integral_comp_comm hV

/-- The centered local mean bound for an actual real signal with explicit complexification. -/
theorem norm_integral_centered_localTilt_real_le
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hmoment : (∫ x, Real.exp (Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64)
    {V : Ω → EuclideanSpace ℝ ι} (hV : MemLp V 2 μ)
    (hcenter : (∫ x, V x ∂μ) = 0) :
    ‖∫ x, normalizedDensity μ (fun y => Complex.exp (Φ y)) x •
      realEuclideanComplexification (V x) ∂μ‖ ≤
        64 * (A * K + B * Real.sqrt K) * Real.sqrt (∫ x, ‖V x‖ ^ 2 ∂μ) := by
  have hVc := memLp_realEuclideanComplexification hV
  have hcenterC : (∫ x, realEuclideanComplexification (V x) ∂μ) = 0 := by
    rw [integral_realEuclideanComplexification (hV.integrable (by norm_num)), hcenter, map_zero]
  have hmean := norm_integral_centered_localTilt_le hΘm hΘ hΦm hA hB hK
    hΦ hexp hmoment hsmall hVc hcenterC
  simpa only [realEuclideanComplexification.norm_map] using hmean

/-- Normalized likelihood L² control follows from the actual local perturbation and partition. -/
theorem integral_sq_norm_normalizedDensity_localTilt_sub_one_le
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hmoment : (∫ x, Real.exp (Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) :
    (∫ x, ‖normalizedDensity μ (fun y => Complex.exp (Φ y)) x - 1‖ ^ 2 ∂μ) ≤
      4096 * (A ^ 2 * K ^ 2 + B ^ 2 * K) := by
  have hL2 := memLp_cexp_sub_one_local hΘm hΘ hΦm hA hB hK hΦ hexp hsmall
  have hquarter := integral_sq_norm_cexp_sub_one_local_le_quarter
    hΘm hΘ hΦm hA hB hK hΦ hexp hmoment hsmall
  have hsqrt : Real.sqrt (∫ x, ‖Complex.exp (Φ x) - 1‖ ^ 2 ∂μ) ≤ 1 / 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; exact hquarter)
  have hnorm := integral_sq_norm_normalizedDensity_sub_one_le_four_of_sqrt hL2 hsqrt
  have hraw := integral_sq_norm_cexp_sub_one_le_local
    hΘm hΘ hΦm hA hB hK hΦ hexp hmoment hsmall
  linarith

/-- Real centered-signal adapter with the original exponential coefficient restored. -/
theorem norm_integral_centered_localTilt_real_le_scaled
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) (hc : 0 < c)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (c * Θ x)) μ)
    (hmoment : (∫ x, Real.exp (c * Θ x) ∂μ) ≤ Real.exp K)
    (hsmall : (A / c) * K + (B / Real.sqrt c) * Real.sqrt K ≤ 1 / 64)
    {V : Ω → EuclideanSpace ℝ ι} (hV : MemLp V 2 μ)
    (hcenter : (∫ x, V x ∂μ) = 0) :
    ‖∫ x, normalizedDensity μ (fun y => Complex.exp (Φ y)) x •
      realEuclideanComplexification (V x) ∂μ‖ ≤
        64 * ((A / c) * K + (B / Real.sqrt c) * Real.sqrt K) *
          Real.sqrt (∫ x, ‖V x‖ ^ 2 ∂μ) :=
  norm_integral_centered_localTilt_real_le (measurable_const.mul hΘm)
    (fun x => mul_nonneg hc.le (hΘ x)) hΦm
    (div_nonneg hA hc.le) (div_nonneg hB (Real.sqrt_nonneg c)) hK
    (localTilt_scaled_exponent_bound hc hΦ) hexp hmoment hsmall hV hcenter

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- Genuine integrability of the normalized weighted observable is derived from L² products. -/
theorem integrable_normalized_localTilt_smul
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64) (hU : MemLp U 2 μ) :
    Integrable
      (fun x => normalizedDensity μ (fun y => Complex.exp (Φ y)) x • U x) μ := by
  have hL2 := memLp_cexp_sub_one_local hΘm hΘ hΦm hA hB hK hΦ hexp hsmall
  exact integrable_normalizedDensity_smul
    (integrable_smul_of_memLp_two (memLp_of_memLp_sub_one hL2) hU)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
/-- The same actual vector integrability after restoring the exponential coefficient. -/
theorem integrable_normalized_localTilt_smul_scaled
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) (hc : 0 < c)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (c * Θ x)) μ)
    (hsmall : (A / c) * K + (B / Real.sqrt c) * Real.sqrt K ≤ 1 / 64)
    (hU : MemLp U 2 μ) :
    Integrable
      (fun x => normalizedDensity μ (fun y => Complex.exp (Φ y)) x • U x) μ :=
  integrable_normalized_localTilt_smul (measurable_const.mul hΘm)
    (fun x => mul_nonneg hc.le (hΘ x)) hΦm
    (div_nonneg hA hc.le) (div_nonneg hB (Real.sqrt_nonneg c)) hK
    (localTilt_scaled_exponent_bound hc hΦ) hexp hsmall hU

/-- Genuine normalized-vector integrability for the real signal's explicit complexification. -/
theorem integrable_normalized_localTilt_real_smul
    (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x) (hΦm : Measurable Φ)
    {A B K : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hΦ : ∀ x, ‖Φ x‖ ≤ A * Θ x + B * Real.sqrt (Θ x))
    (hexp : Integrable (fun x => Real.exp (Θ x)) μ)
    (hsmall : A * K + B * Real.sqrt K ≤ 1 / 64)
    {V : Ω → EuclideanSpace ℝ ι} (hV : MemLp V 2 μ) :
    Integrable (fun x => normalizedDensity μ (fun y => Complex.exp (Φ y)) x •
      realEuclideanComplexification (V x)) μ :=
  integrable_normalized_localTilt_smul hΘm hΘ hΦm hA hB hK hΦ hexp hsmall
    (memLp_realEuclideanComplexification hV)

end SqrtDiffusion.Posterior
