import SqrtDiffusion.Posterior.GaussianParityBounds
import SqrtDiffusion.Posterior.GaussianHypercontractivity

/-! # Positive Gaussian tilt partitions and exact scalar quotient parity -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Jensen's exponential inequality, proved by integrating the global tangent bound. -/
theorem exp_integral_le_integral_exp_real (φ : Ω → ℝ)
    (hφ : Integrable φ μ) (hexp : Integrable (fun ω => Real.exp (φ ω)) μ) :
    Real.exp (∫ ω, φ ω ∂μ) ≤ ∫ ω, Real.exp (φ ω) ∂μ := by
  let m := ∫ ω, φ ω ∂μ
  have hbound : ∀ ω, Real.exp m * (1 + (φ ω - m)) ≤ Real.exp (φ ω) := by
    intro ω
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (φ ω - m)) (Real.exp_nonneg m)
    rw [← Real.exp_add, show m + (φ ω - m) = φ ω by ring] at h
    simpa only [add_comm] using h
  have hi : Integrable (fun ω => Real.exp m * (1 + (φ ω - m))) μ :=
    ((integrable_const _).add (hφ.sub (integrable_const _))).const_mul _
  have h := integral_mono hi hexp hbound
  rw [integral_const_mul,
    integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => φ ω - m)
      (integrable_const _) (hφ.sub (integrable_const _)),
    integral_sub (f := φ) (g := fun _ => m) hφ (integrable_const _)] at h
  simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul, m, sub_self, add_zero, mul_one] using h

omit [IsProbabilityMeasure μ] in
theorem eLpNorm_two_le_of_integral_sq_le_real (f : Ω → ℝ) (hf : MemLp f 2 μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∫ ω, f ω ^ 2 ∂μ ≤ C ^ 2) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal C := by
  have hs : Real.sqrt (∫ ω, f ω ^ 2 ∂μ) ≤ C := by
    calc
      _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hbound
      _ = C := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  apply ENNReal.ofReal_le_ofReal
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    inv_eq_one_div, ← Real.sqrt_eq_rpow] using hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual partition at a Gaussian amplitude and a separately fixed anchor weight. -/
def gaussianTiltPartition (μ : Measure Ω) (a t : ℝ) (β : E) (U : Ω → E) (g : E) : ℝ :=
  gaussianWeightedNumerator μ t (fun ω => Real.exp (a * ⟪β, U ω⟫)) U g

theorem integrable_bounded_signal (U : Ω → E) (hUmeas : Measurable U)
    (R : ℝ) (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) : Integrable U μ := by
  exact (integrable_const (μ := μ) R).mono' hUmeas.aestronglyMeasurable hUbound

omit [FiniteDimensional ℝ E] in
theorem integrable_bounded_anchorWeight (a : ℝ) (β : E) (U : Ω → E)
    (hUmeas : Measurable U) (R : ℝ) (_hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) :
    Integrable (fun ω => Real.exp (a * ⟪β, U ω⟫)) μ := by
  refine integrable_of_ae_abs_bound _ (by fun_prop) (Real.exp (|a| * ‖β‖ * R)) ?_
  filter_upwards [hUbound] with ω hω
  rw [Real.abs_exp]
  apply Real.exp_monotone
  calc
    _ ≤ |a * ⟪β, U ω⟫| := le_abs_self _
    _ = |a| * |⟪β, U ω⟫| := abs_mul _ _
    _ ≤ |a| * (‖β‖ * R) := by
      gcongr
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
    _ = _ := by ring

theorem gaussianTiltPartition_lower (a t : ℝ) (β : E) (U : Ω → E) (g : E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hcenter : ∫ ω, U ω ∂μ = 0) :
    Real.exp (-t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) ≤ gaussianTiltPartition μ a t β U g := by
  let φ := fun ω => a * ⟪β, U ω⟫ + t * ⟪U ω, g⟫ - t ^ 2 * ‖U ω‖ ^ 2 / 2
  have hiU := integrable_bounded_signal U hUmeas R hUbound
  have hiβ : Integrable (fun ω => ⟪β, U ω⟫) μ := (innerSL ℝ β).integrable_comp hiU
  have hig : Integrable (fun ω => ⟪U ω, g⟫) μ := by
    have h : Integrable (fun ω => ⟪g, U ω⟫) μ := (innerSL ℝ g).integrable_comp hiU
    exact h.congr (Filter.Eventually.of_forall fun ω => (real_inner_comm g (U ω)).symm)
  have hinorm : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    refine integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 2) ?_
    filter_upwards [hUbound] with ω hω
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hiφ : Integrable φ μ := ((hiβ.const_mul a).add (hig.const_mul t)).sub
    ((hinorm.const_mul (t ^ 2)).div_const 2)
  have hwbound : ∀ᵐ ω ∂μ, |Real.exp (a * ⟪β, U ω⟫)| ≤ Real.exp (|a| * ‖β‖ * R) := by
    filter_upwards [hUbound] with ω hω
    rw [Real.abs_exp]
    apply Real.exp_monotone
    calc
      _ ≤ |a * ⟪β, U ω⟫| := le_abs_self _
      _ = |a| * |⟪β, U ω⟫| := abs_mul _ _
      _ ≤ |a| * (‖β‖ * R) := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
      _ = _ := by ring
  have hexp : Integrable (fun ω => Real.exp (φ ω)) μ := by
    have heq (ω : Ω) : Real.exp (φ ω) = Real.exp (a * ⟪β, U ω⟫) *
        gaussianExponential t g (U ω) := by
      unfold gaussianExponential
      rw [← Real.exp_add]
      congr 1
      dsimp [φ]
      ring
    simp_rw [heq]
    exact integrable_bounded_gaussianNumerator_section t g U _ hUmeas (by fun_prop)
      R (Real.exp (|a| * ‖β‖ * R)) hR (Real.exp_nonneg _) hUbound hwbound
  have hmean : ∫ ω, φ ω ∂μ = -t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2 := by
    dsimp [φ]
    rw [integral_sub (f := fun ω => a * ⟪β, U ω⟫ + t * ⟪U ω, g⟫)
      (g := fun ω => t ^ 2 * ‖U ω‖ ^ 2 / 2) ((hiβ.const_mul a).add (hig.const_mul t))
      ((hinorm.const_mul (t ^ 2)).div_const 2),
      integral_add (f := fun ω => a * ⟪β, U ω⟫) (g := fun ω => t * ⟪U ω, g⟫)
        (hiβ.const_mul a) (hig.const_mul t),
      integral_const_mul, integral_const_mul, integral_div, integral_const_mul]
    rw [integral_inner hiU β, hcenter, inner_zero_right]
    have hg : ∫ ω, ⟪U ω, g⟫ ∂μ = 0 := by
      simp only [real_inner_comm]
      rw [integral_inner hiU g, hcenter, inner_zero_right]
    rw [hg]
    ring
  have h := exp_integral_le_integral_exp_real φ hiφ hexp
  rw [hmean] at h
  convert h using 1
  unfold gaussianTiltPartition gaussianWeightedNumerator
  apply integral_congr_ae
  filter_upwards [] with ω
  unfold gaussianExponential
  rw [← Real.exp_add]
  congr 1
  dsimp [φ]
  ring

theorem gaussianTiltPartition_pos (a t : ℝ) (β : E) (U : Ω → E) (g : E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hcenter : ∫ ω, U ω ∂μ = 0) :
    0 < gaussianTiltPartition μ a t β U g :=
  (Real.exp_pos _).trans_le (gaussianTiltPartition_lower a t β U g hUmeas R hR hUbound hcenter)

theorem gaussianTiltPartition_lower_half (a t : ℝ) (β : E) (U : Ω → E) (g : E)
    (hUmeas : Measurable U) (R : ℝ) (hR : 0 ≤ R)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hcenter : ∫ ω, U ω ∂μ = 0)
    (hsmall : t ^ 2 * R ^ 2 ≤ 1) :
    (1 / 2 : ℝ) ≤ gaussianTiltPartition μ a t β U g := by
  have hinorm : Integrable (fun ω => ‖U ω‖ ^ 2) μ := by
    refine integrable_of_ae_abs_bound _ (by fun_prop) (R ^ 2) ?_
    filter_upwards [hUbound] with ω hω
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hmoment : ∫ ω, ‖U ω‖ ^ 2 ∂μ ≤ R ^ 2 := by
    calc
      _ ≤ ∫ _ : Ω, R ^ 2 ∂μ := by
        apply integral_mono_ae hinorm (integrable_const _)
        filter_upwards [hUbound] with ω hω
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2
      _ = _ := by simp
  have hbound : t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2 ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hmoment (sq_nonneg t)]
  have he := exp_le_two_of_le_half _ hbound
  have hlower : (1 / 2 : ℝ) ≤ Real.exp (-t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) := by
    rw [show -t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2 =
      -(t ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂μ) / 2) by ring,
      Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    nlinarith
  exact hlower.trans (gaussianTiltPartition_lower a t β U g hUmeas R hR hUbound hcenter)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussianEvenPart_div_eq (N Z : E → ℝ) (g : E)
    (hZ : Z g ≠ 0) (hZneg : Z (-g) ≠ 0) :
    gaussianEvenPart (fun x => N x / Z x) g =
      (gaussianEvenPart N g * gaussianEvenPart Z g -
        gaussianOddPart N g * gaussianOddPart Z g) / (Z g * Z (-g)) := by
  simp only [gaussianEvenPart, gaussianOddPart, smul_eq_mul]
  field_simp
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gaussianEvenPart_div_norm_le (N Z : E → ℝ) (g : E)
    (hZ : (1 / 2 : ℝ) ≤ Z g) (hZneg : (1 / 2 : ℝ) ≤ Z (-g)) :
    ‖gaussianEvenPart (fun x => N x / Z x) g‖ ≤
      4 * ‖gaussianEvenPart N g * gaussianEvenPart Z g -
        gaussianOddPart N g * gaussianOddPart Z g‖ := by
  have hpos : 0 < Z g := by linarith
  have hnpos : 0 < Z (-g) := by linarith
  rw [gaussianEvenPart_div_eq N Z g hpos.ne' hnpos.ne', norm_div,
    Real.norm_of_nonneg (mul_pos hpos hnpos).le]
  apply (div_le_iff₀ (mul_pos hpos hnpos)).2
  have hden : (1 / 4 : ℝ) ≤ Z g * Z (-g) := by nlinarith [mul_le_mul hZ hZneg (by norm_num) hpos.le]
  nlinarith [mul_le_mul_of_nonneg_left hden
    (norm_nonneg (gaussianEvenPart N g * gaussianEvenPart Z g -
      gaussianOddPart N g * gaussianOddPart Z g))]

theorem eLpNorm_gaussianEvenPart_div_le (N Z : E → ℝ) (p q : ℝ≥0∞) (hp : 1 ≤ p)
    [q.HolderTriple q p] (hNmeas : Measurable N) (hZmeas : Measurable Z)
    (hZ : ∀ g, (1 / 2 : ℝ) ≤ Z g)
    (hNe : MemLp (gaussianEvenPart N) q (stdGaussian E))
    (hNo : MemLp (gaussianOddPart N) q (stdGaussian E))
    (hZe : MemLp (gaussianEvenPart Z) q (stdGaussian E))
    (hZo : MemLp (gaussianOddPart Z) q (stdGaussian E)) :
    MemLp (gaussianEvenPart (fun g => N g / Z g)) p (stdGaussian E) ∧
      eLpNorm (gaussianEvenPart (fun g => N g / Z g)) p (stdGaussian E) ≤
        4 * (eLpNorm (gaussianEvenPart N) q (stdGaussian E) *
          eLpNorm (gaussianEvenPart Z) q (stdGaussian E) +
        eLpNorm (gaussianOddPart N) q (stdGaussian E) *
          eLpNorm (gaussianOddPart Z) q (stdGaussian E)) := by
  let B := fun g => gaussianEvenPart N g * gaussianEvenPart Z g -
    gaussianOddPart N g * gaussianOddPart Z g
  have hiB : MemLp B p (stdGaussian E) := (hNe.mul hZe).sub (hNo.mul hZo)
  have hmeas : Measurable (gaussianEvenPart (fun g => N g / Z g)) := by
    unfold gaussianEvenPart
    fun_prop
  have hbound : ∀ᵐ g ∂stdGaussian E,
      ‖gaussianEvenPart (fun x => N x / Z x) g‖ ≤ 4 * ‖B g‖ :=
    Filter.Eventually.of_forall fun g => gaussianEvenPart_div_norm_le N Z g (hZ g) (hZ (-g))
  have hi := (hiB.const_smul (4 : ℝ)).mono hmeas.aestronglyMeasurable
    (by simpa only [Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] using hbound)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ENNReal.ofReal 4 * eLpNorm B p (stdGaussian E) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas.aestronglyMeasurable hbound p
    _ ≤ 4 * (eLpNorm (gaussianEvenPart N * gaussianEvenPart Z) p (stdGaussian E) +
        eLpNorm (gaussianOddPart N * gaussianOddPart Z) p (stdGaussian E)) := by
      norm_num only [ENNReal.ofReal_ofNat]
      gcongr
      exact eLpNorm_sub_le hp
    _ ≤ _ := by
      gcongr
      · exact eLpNorm_smul_le_mul_eLpNorm hNe.aestronglyMeasurable hZe.aestronglyMeasurable
      · exact eLpNorm_smul_le_mul_eLpNorm hNo.aestronglyMeasurable hZo.aestronglyMeasurable

theorem integrable_bounded_gaussianNumerator_mix (t ρ σ : ℝ) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun h => gaussianWeightedNumerator μ t w U (ρ • g + σ • h)) (stdGaussian E) :=
  (integrable_bounded_gaussianExponential_affine t ρ σ g U w hUmeas hwmeas R W hR hW
    hUbound hwbound).integral_prod_left

theorem gaussianMehler_bounded_evenNumerator (t ρ : ℝ) (hρ : |ρ| ≤ 1)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    gaussianMehler ρ (gaussianWeightedEvenNumerator μ t w U) =
      gaussianWeightedEvenNumerator μ (t * ρ) w U := by
  let σ := Real.sqrt (1 - ρ ^ 2)
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, (abs_nonneg ρ)]
  have hrot : ρ ^ 2 + σ ^ 2 = 1 := by dsimp [σ]; rw [Real.sq_sqrt (by linarith)]; ring
  have heq (s : ℝ) : gaussianWeightedEvenNumerator μ s w U =
      gaussianEvenPart (gaussianWeightedNumerator μ s w U) := by
    funext g
    exact gaussianWeightedEvenNumerator_eq_evenPart s g U w hUmeas hwmeas R W hR hW hUbound hwbound
  rw [heq t, heq (t * ρ)]
  funext g
  have hi := integrable_bounded_gaussianNumerator_mix t ρ σ g U w hUmeas hwmeas R W hR hW hUbound hwbound
  have hineg : Integrable (fun h => gaussianWeightedNumerator μ t w U (-(ρ • g + σ • h)))
      (stdGaussian E) := by
    have h := integrable_bounded_gaussianNumerator_mix t (-ρ) (-σ) g U w
      hUmeas hwmeas R W hR hW hUbound hwbound
    convert h using 1
    funext h
    congr 1
    module
  unfold gaussianMehler
  change (∫ h, gaussianEvenPart (gaussianWeightedNumerator μ t w U)
    (ρ • g + σ • h) ∂stdGaussian E) = _
  rw [integral_gaussianEvenPart_mix ρ σ _ g hi hineg]
  have hfun : (fun x => ∫ h, gaussianWeightedNumerator μ t w U (ρ • x + σ • h) ∂stdGaussian E) =
      gaussianWeightedNumerator μ (t * ρ) w U := by
    funext x
    exact integral_bounded_gaussianWeightedNumerator_mehler t ρ σ hrot x U w hUmeas hwmeas
      R W hR hW hUbound hwbound
  rw [hfun]

theorem gaussianMehler_bounded_oddNumerator (t ρ : ℝ) (hρ : |ρ| ≤ 1)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    gaussianMehler ρ (gaussianWeightedOddNumerator μ t w U) =
      gaussianWeightedOddNumerator μ (t * ρ) w U := by
  let σ := Real.sqrt (1 - ρ ^ 2)
  have hρsq : ρ ^ 2 ≤ 1 := by nlinarith [sq_abs ρ, (abs_nonneg ρ)]
  have hrot : ρ ^ 2 + σ ^ 2 = 1 := by dsimp [σ]; rw [Real.sq_sqrt (by linarith)]; ring
  have heq (s : ℝ) : gaussianWeightedOddNumerator μ s w U =
      gaussianOddPart (gaussianWeightedNumerator μ s w U) := by
    funext g
    exact gaussianWeightedOddNumerator_eq_oddPart s g U w hUmeas hwmeas R W hR hW hUbound hwbound
  rw [heq t, heq (t * ρ)]
  funext g
  have hi := integrable_bounded_gaussianNumerator_mix t ρ σ g U w hUmeas hwmeas R W hR hW hUbound hwbound
  have hineg : Integrable (fun h => gaussianWeightedNumerator μ t w U (-(ρ • g + σ • h)))
      (stdGaussian E) := by
    have h := integrable_bounded_gaussianNumerator_mix t (-ρ) (-σ) g U w
      hUmeas hwmeas R W hR hW hUbound hwbound
    convert h using 1
    funext h
    congr 1
    module
  unfold gaussianMehler
  change (∫ h, gaussianOddPart (gaussianWeightedNumerator μ t w U)
    (ρ • g + σ • h) ∂stdGaussian E) = _
  rw [integral_gaussianOddPart_mix ρ σ _ g hi hineg]
  have hfun : (fun x => ∫ h, gaussianWeightedNumerator μ t w U (ρ • x + σ • h) ∂stdGaussian E) =
      gaussianWeightedNumerator μ (t * ρ) w U := by
    funext x
    exact integral_bounded_gaussianWeightedNumerator_mehler t ρ σ hrot x U w hUmeas hwmeas
      R W hR hW hUbound hwbound
  rw [hfun]

theorem gaussianEvenNumerator_hypercontractive (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    MemLp (gaussianWeightedEvenNumerator μ (t * ρ) w U) (ENNReal.ofReal p) (stdGaussian E) ∧
      eLpNorm (gaussianWeightedEvenNumerator μ (t * ρ) w U) (ENNReal.ofReal p) (stdGaussian E) ≤
        eLpNorm (gaussianWeightedEvenNumerator μ t w U) 2 (stdGaussian E) := by
  have h := gaussianMehler_hypercontractive ρ p hp hρ hρp
    (memLp_two_bounded_gaussianWeightedEvenNumerator t U w hUmeas hwmeas R W hR hW hUbound hwbound)
  rw [gaussianMehler_bounded_evenNumerator t ρ hρ U w hUmeas hwmeas R W hR hW hUbound hwbound] at h
  exact h

theorem gaussianOddNumerator_hypercontractive (t ρ p : ℝ) (hp : 2 ≤ p)
    (hρ : |ρ| ≤ 1) (hρp : (p - 1) * ρ ^ 2 ≤ 1)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    MemLp (gaussianWeightedOddNumerator μ (t * ρ) w U) (ENNReal.ofReal p) (stdGaussian E) ∧
      eLpNorm (gaussianWeightedOddNumerator μ (t * ρ) w U) (ENNReal.ofReal p) (stdGaussian E) ≤
        eLpNorm (gaussianWeightedOddNumerator μ t w U) 2 (stdGaussian E) := by
  have h := gaussianMehler_hypercontractive ρ p hp hρ hρp
    (memLp_two_bounded_gaussianWeightedOddNumerator t U w hUmeas hwmeas R W hR hW hUbound hwbound)
  rw [gaussianMehler_bounded_oddNumerator t ρ hρ U w hUmeas hwmeas R W hR hW hUbound hwbound] at h
  exact h

end SqrtDiffusion.Posterior
