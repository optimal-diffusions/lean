import SqrtDiffusion.Posterior.GaussianMehlerKernel

/-! # Gaussian reflection, parity, and bounded scalar replicas -/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurePreserving_neg_stdGaussian :
    MeasurePreserving (fun g : E => -g) (stdGaussian E) (stdGaussian E) := by
  refine ⟨(by fun_prop), ?_⟩
  simpa only [LinearIsometryEquiv.coe_neg] using
    stdGaussian_map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Even part under reflection of the Gaussian argument. -/
def gaussianEvenPart (f : E → F) (g : E) : F := (2 : ℝ)⁻¹ • (f g + f (-g))

/-- Odd part under reflection of the Gaussian argument. -/
def gaussianOddPart (f : E → F) (g : E) : F := (2 : ℝ)⁻¹ • (f g - f (-g))

omit [NormedSpace ℝ F] in
theorem eLpNorm_gaussian_reflection (f : E → F) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f (stdGaussian E)) :
    eLpNorm (fun g => f (-g)) p (stdGaussian E) = eLpNorm f p (stdGaussian E) := by
  exact eLpNorm_comp_measurePreserving hf measurePreserving_neg_stdGaussian

theorem eLpNorm_gaussianEvenPart_le (f : E → F) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (stdGaussian E)) :
    eLpNorm (gaussianEvenPart f) p (stdGaussian E) ≤ eLpNorm f p (stdGaussian E) := by
  have heq : gaussianEvenPart f = (2 : ℝ)⁻¹ • (f + fun g => f (-g)) := rfl
  have hc : ‖(2 : ℝ)⁻¹‖ₑ + ‖(2 : ℝ)⁻¹‖ₑ = 1 := by
    simp only [Real.enorm_eq_ofReal (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  calc
    _ = ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (f + fun g => f (-g)) p (stdGaussian E) := by
      rw [heq, eLpNorm_const_smul]
    _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * (eLpNorm f p (stdGaussian E) +
        eLpNorm (fun g => f (-g)) p (stdGaussian E)) := by
      gcongr
      exact eLpNorm_add_le hp
    _ = (‖(2 : ℝ)⁻¹‖ₑ + ‖(2 : ℝ)⁻¹‖ₑ) * eLpNorm f p (stdGaussian E) := by
      rw [eLpNorm_gaussian_reflection f p hf, mul_add, add_mul]
    _ = _ := by rw [hc, one_mul]

theorem eLpNorm_gaussianOddPart_le (f : E → F) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hf : AEStronglyMeasurable f (stdGaussian E)) :
    eLpNorm (gaussianOddPart f) p (stdGaussian E) ≤ eLpNorm f p (stdGaussian E) := by
  have heq : gaussianOddPart f = (2 : ℝ)⁻¹ • (f - fun g => f (-g)) := rfl
  have hc : ‖(2 : ℝ)⁻¹‖ₑ + ‖(2 : ℝ)⁻¹‖ₑ = 1 := by
    simp only [Real.enorm_eq_ofReal (by positivity : 0 ≤ (2 : ℝ)⁻¹)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  calc
    _ = ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (f - fun g => f (-g)) p (stdGaussian E) := by
      rw [heq, eLpNorm_const_smul]
    _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * (eLpNorm f p (stdGaussian E) +
        eLpNorm (fun g => f (-g)) p (stdGaussian E)) := by
      gcongr
      exact eLpNorm_sub_le hp
    _ = (‖(2 : ℝ)⁻¹‖ₑ + ‖(2 : ℝ)⁻¹‖ₑ) * eLpNorm f p (stdGaussian E) := by
      rw [eLpNorm_gaussian_reflection f p hf, mul_add, add_mul]
    _ = _ := by rw [hc, one_mul]

theorem memLp_gaussianEvenPart (f : E → F) (p : ℝ≥0∞) (hf : MemLp f p (stdGaussian E)) :
    MemLp (gaussianEvenPart f) p (stdGaussian E) :=
  (hf.add (hf.comp_measurePreserving measurePreserving_neg_stdGaussian)).const_smul _

theorem memLp_gaussianOddPart (f : E → F) (p : ℝ≥0∞) (hf : MemLp f p (stdGaussian E)) :
    MemLp (gaussianOddPart f) p (stdGaussian E) :=
  (hf.sub (hf.comp_measurePreserving measurePreserving_neg_stdGaussian)).const_smul _

/-- Reflection commutes with Gaussian affine averaging by reflecting the fresh Gaussian. -/
theorem integral_gaussian_reflection_mix (ρ σ : ℝ) (f : E → F) (g : E) :
    ∫ h, f (ρ • (-g) + σ • h) ∂stdGaussian E =
      ∫ h, f (-(ρ • g + σ • h)) ∂stdGaussian E := by
  have hchange := measurePreserving_neg_stdGaussian.integral_comp measurableEmbedding_neg
    (fun h : E => f (ρ • (-g) + σ • h))
  have heq (h : E) : ρ • (-g) + σ • (-h) = -(ρ • g + σ • h) := by module
  simpa only [heq] using hchange.symm

/-- Parity averaging is legitimate under the displayed integrable-section hypotheses. -/
theorem integral_gaussianEvenPart_mix (ρ σ : ℝ) (f : E → F) (g : E)
    (hf : Integrable (fun h => f (ρ • g + σ • h)) (stdGaussian E))
    (hfneg : Integrable (fun h => f (-(ρ • g + σ • h))) (stdGaussian E)) :
    ∫ h, gaussianEvenPart f (ρ • g + σ • h) ∂stdGaussian E =
      gaussianEvenPart (fun x => ∫ h, f (ρ • x + σ • h) ∂stdGaussian E) g := by
  simp only [gaussianEvenPart]
  rw [integral_smul, integral_add hf hfneg, integral_gaussian_reflection_mix]

theorem integral_gaussianOddPart_mix (ρ σ : ℝ) (f : E → F) (g : E)
    (hf : Integrable (fun h => f (ρ • g + σ • h)) (stdGaussian E))
    (hfneg : Integrable (fun h => f (-(ρ • g + σ • h))) (stdGaussian E)) :
    ∫ h, gaussianOddPart f (ρ • g + σ • h) ∂stdGaussian E =
      gaussianOddPart (fun x => ∫ h, f (ρ • x + σ • h) ∂stdGaussian E) g := by
  simp only [gaussianOddPart]
  rw [integral_smul, integral_sub hf hfneg, integral_gaussian_reflection_mix]

section BoundedScalarParity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A real linear combination of the two reflected likelihoods. -/
def gaussianParityExponential (ε t : ℝ) (g u : E) : ℝ :=
  (gaussianExponential t g u + ε * gaussianExponential t (-g) u) / 2

theorem integrable_bounded_gaussianCrossReplica (t : ℝ) (U V : Ω → E) (w w' : Ω → ℝ)
    (hUmeas : Measurable U) (hVmeas : Measurable V)
    (hwmeas : Measurable w) (hw'meas : Measurable w')
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hVbound : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ R)
    (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) (hw'bound : ∀ᵐ ω ∂μ, |w' ω| ≤ W) :
    Integrable (fun z : E × (Ω × Ω) =>
      (w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
        (w' z.2.2 * gaussianExponential t z.1 (V z.2.2)))
      ((stdGaussian E).prod (μ.prod μ)) := by
  let f := fun z : E × (Ω × Ω) =>
    (w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
      (w' z.2.2 * gaussianExponential t z.1 (V z.2.2))
  have hmeas : Measurable f := by dsimp [f]; unfold gaussianExponential; fun_prop
  have hi : Integrable (fun z : E × (Ω × Ω) =>
      W ^ 2 * Real.exp ((2 * |t| * R) * ‖z.1‖)) ((stdGaussian E).prod (μ.prod μ)) := by
    simpa only [mul_one] using
      ((integrable_exp_norm_stdGaussian (E := E) (2 * |t| * R)).const_mul (W ^ 2)).mul_prod
        (integrable_const (μ := μ.prod μ) (1 : ℝ))
  refine hi.mono' hmeas.aestronglyMeasurable ?_
  have hU1 : ∀ᵐ p ∂μ.prod μ, ‖U p.1‖ ≤ R :=
    (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hUbound
  have hV2 : ∀ᵐ p ∂μ.prod μ, ‖V p.2‖ ≤ R :=
    (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hVbound
  have hw1 : ∀ᵐ p ∂μ.prod μ, |w p.1| ≤ W :=
    (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
  have hw2 : ∀ᵐ p ∂μ.prod μ, |w' p.2| ≤ W :=
    (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hw'bound
  have hpair := hU1.and (hV2.and (hw1.and hw2))
  have htriple : ∀ᵐ z ∂(stdGaussian E).prod (μ.prod μ),
      ‖U z.2.1‖ ≤ R ∧ ‖V z.2.2‖ ≤ R ∧ |w z.2.1| ≤ W ∧ |w' z.2.2| ≤ W :=
    (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ.prod μ)).tendsto_ae.eventually hpair
  filter_upwards [htriple] with z hz
  change ‖(w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
      (w' z.2.2 * gaussianExponential t z.1 (V z.2.2))‖ ≤ _
  simp only [norm_mul]
  rw [Real.norm_eq_abs (w z.2.1), Real.norm_eq_abs (w' z.2.2)]
  calc
    _ ≤ (W * Real.exp (|t| * R * ‖z.1‖)) * (W * Real.exp (|t| * R * ‖z.1‖)) := by
      apply mul_le_mul
      · exact mul_le_mul hz.2.2.1 (norm_gaussianExponential_le t R hR z.1 (U z.2.1) hz.1)
          (norm_nonneg _) hW
      · exact mul_le_mul hz.2.2.2 (norm_gaussianExponential_le t R hR z.1 (V z.2.2) hz.2.1)
          (norm_nonneg _) hW
      · positivity
      · positivity
    _ = W ^ 2 * (Real.exp (|t| * R * ‖z.1‖) * Real.exp (|t| * R * ‖z.1‖)) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      congr 1
      ring

theorem integrable_bounded_gaussianParityReplica (ε t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun z : E × (Ω × Ω) =>
      (w z.2.1 * gaussianParityExponential ε t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianParityExponential ε t z.1 (U z.2.2)))
      ((stdGaussian E).prod (μ.prod μ)) := by
  have hUn : ∀ᵐ ω ∂μ, ‖-U ω‖ ≤ R := by simpa only [norm_neg] using hUbound
  have h00 := integrable_bounded_gaussianCrossReplica t U U w w hUmeas hUmeas hwmeas hwmeas
    R W hR hW hUbound hUbound hwbound hwbound
  have h01 := integrable_bounded_gaussianCrossReplica t U (fun ω => -U ω) w w
    hUmeas hUmeas.neg hwmeas hwmeas R W hR hW hUbound hUn hwbound hwbound
  have h10 := integrable_bounded_gaussianCrossReplica t (fun ω => -U ω) U w w
    hUmeas.neg hUmeas hwmeas hwmeas R W hR hW hUn hUbound hwbound hwbound
  have h11 := integrable_bounded_gaussianCrossReplica t (fun ω => -U ω) (fun ω => -U ω) w w
    hUmeas.neg hUmeas.neg hwmeas hwmeas R W hR hW hUn hUn hwbound hwbound
  have heq (z : E × (Ω × Ω)) :
      (w z.2.1 * gaussianParityExponential ε t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianParityExponential ε t z.1 (U z.2.2)) =
      (((w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianExponential t z.1 (U z.2.2)) +
        ε * ((w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianExponential t z.1 (-U z.2.2)))) +
        (ε * ((w z.2.1 * gaussianExponential t z.1 (-U z.2.1)) *
        (w z.2.2 * gaussianExponential t z.1 (U z.2.2))) +
        ε ^ 2 * ((w z.2.1 * gaussianExponential t z.1 (-U z.2.1)) *
        (w z.2.2 * gaussianExponential t z.1 (-U z.2.2))))) / 4 := by
    simp only [gaussianParityExponential, gaussianExponential_neg]
    ring
  simp_rw [heq]
  exact ((h00.add (h01.const_mul ε)).add
    ((h10.const_mul ε).add (h11.const_mul (ε ^ 2)))).div_const 4

theorem integrable_bounded_gaussianEvenReplica (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun z : E × (Ω × Ω) =>
      (w z.2.1 * gaussianExponentialEven t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianExponentialEven t z.1 (U z.2.2)))
      ((stdGaussian E).prod (μ.prod μ)) := by
  simpa only [gaussianParityExponential, gaussianExponentialEven, one_mul] using
    integrable_bounded_gaussianParityReplica 1 t U w hUmeas hwmeas R W hR hW hUbound hwbound

theorem integrable_bounded_gaussianOddReplica (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun z : E × (Ω × Ω) =>
      (w z.2.1 * gaussianExponentialOdd t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianExponentialOdd t z.1 (U z.2.2)))
      ((stdGaussian E).prod (μ.prod μ)) := by
  simpa only [gaussianParityExponential, gaussianExponentialOdd, neg_one_mul,
    ← sub_eq_add_neg] using integrable_bounded_gaussianParityReplica (-1) t U w hUmeas hwmeas
      R W hR hW hUbound hwbound

def gaussianWeightedEvenNumerator (μ : Measure Ω) (t : ℝ) (w : Ω → ℝ) (U : Ω → E) (g : E) : ℝ :=
  ∫ ω, w ω * gaussianExponentialEven t g (U ω) ∂μ

def gaussianWeightedOddNumerator (μ : Measure Ω) (t : ℝ) (w : Ω → ℝ) (U : Ω → E) (g : E) : ℝ :=
  ∫ ω, w ω * gaussianExponentialOdd t g (U ω) ∂μ

theorem gaussianWeightedEvenNumerator_eq_evenPart (t : ℝ) (g : E) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    gaussianWeightedEvenNumerator μ t w U g =
      gaussianEvenPart (gaussianWeightedNumerator μ t w U) g := by
  have heq (ω : Ω) : w ω * gaussianExponentialEven t g (U ω) =
      (w ω * gaussianExponential t g (U ω) + w ω * gaussianExponential t (-g) (U ω)) / 2 := by
    unfold gaussianExponentialEven
    ring
  unfold gaussianWeightedEvenNumerator
  simp_rw [heq]
  rw [integral_div, integral_add
    (integrable_bounded_gaussianNumerator_section t g U w hUmeas hwmeas R W hR hW hUbound hwbound)
    (integrable_bounded_gaussianNumerator_section t (-g) U w hUmeas hwmeas R W hR hW hUbound hwbound)]
  unfold gaussianEvenPart gaussianWeightedNumerator
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

theorem gaussianWeightedOddNumerator_eq_oddPart (t : ℝ) (g : E) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    gaussianWeightedOddNumerator μ t w U g =
      gaussianOddPart (gaussianWeightedNumerator μ t w U) g := by
  have heq (ω : Ω) : w ω * gaussianExponentialOdd t g (U ω) =
      (w ω * gaussianExponential t g (U ω) - w ω * gaussianExponential t (-g) (U ω)) / 2 := by
    unfold gaussianExponentialOdd
    ring
  unfold gaussianWeightedOddNumerator
  simp_rw [heq]
  rw [integral_div, integral_sub
    (integrable_bounded_gaussianNumerator_section t g U w hUmeas hwmeas R W hR hW hUbound hwbound)
    (integrable_bounded_gaussianNumerator_section t (-g) U w hUmeas hwmeas R W hR hW hUbound hwbound)]
  unfold gaussianOddPart gaussianWeightedNumerator
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

/-- Exact cosh replica formula for an arbitrary bounded signal law and signed weight. -/
theorem integral_sq_bounded_gaussianWeightedEvenNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    ∫ g, (gaussianWeightedEvenNumerator μ t w U g) ^ 2 ∂stdGaussian E =
      ∫ ω, (w ω.1 * w ω.2) * Real.cosh (t ^ 2 * ⟪U ω.1, U ω.2⟫) ∂μ.prod μ := by
  have hjoint := integrable_bounded_gaussianEvenReplica t U w hUmeas hwmeas R W hR hW
    hUbound hwbound
  have heq (g : E) : (gaussianWeightedEvenNumerator μ t w U g) ^ 2 =
      ∫ ω, (w ω.1 * gaussianExponentialEven t g (U ω.1)) *
        (w ω.2 * gaussianExponentialEven t g (U ω.2)) ∂μ.prod μ := by
    rw [integral_prod_mul (fun ω => w ω * gaussianExponentialEven t g (U ω))
      (fun ω => w ω * gaussianExponentialEven t g (U ω))]
    simp only [gaussianWeightedEvenNumerator, pow_two]
  simp_rw [heq]
  rw [integral_integral_swap hjoint]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hfactor (g : E) :
      (w ω.1 * gaussianExponentialEven t g (U ω.1)) *
          (w ω.2 * gaussianExponentialEven t g (U ω.2)) =
        (w ω.1 * w ω.2) *
          (gaussianExponentialEven t g (U ω.1) * gaussianExponentialEven t g (U ω.2)) := by ring
  simp_rw [hfactor]
  rw [integral_const_mul, integral_gaussianExponentialEven_mul]

/-- Exact sinh replica formula, including the signs of the signal weights. -/
theorem integral_sq_bounded_gaussianWeightedOddNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    ∫ g, (gaussianWeightedOddNumerator μ t w U g) ^ 2 ∂stdGaussian E =
      ∫ ω, (w ω.1 * w ω.2) * Real.sinh (t ^ 2 * ⟪U ω.1, U ω.2⟫) ∂μ.prod μ := by
  have hjoint := integrable_bounded_gaussianOddReplica t U w hUmeas hwmeas R W hR hW
    hUbound hwbound
  have heq (g : E) : (gaussianWeightedOddNumerator μ t w U g) ^ 2 =
      ∫ ω, (w ω.1 * gaussianExponentialOdd t g (U ω.1)) *
        (w ω.2 * gaussianExponentialOdd t g (U ω.2)) ∂μ.prod μ := by
    rw [integral_prod_mul (fun ω => w ω * gaussianExponentialOdd t g (U ω))
      (fun ω => w ω * gaussianExponentialOdd t g (U ω))]
    simp only [gaussianWeightedOddNumerator, pow_two]
  simp_rw [heq]
  rw [integral_integral_swap hjoint]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hfactor (g : E) :
      (w ω.1 * gaussianExponentialOdd t g (U ω.1)) *
          (w ω.2 * gaussianExponentialOdd t g (U ω.2)) =
        (w ω.1 * w ω.2) *
          (gaussianExponentialOdd t g (U ω.1) * gaussianExponentialOdd t g (U ω.2)) := by ring
  simp_rw [hfactor]
  rw [integral_const_mul, integral_gaussianExponentialOdd_mul]

theorem memLp_two_bounded_gaussianWeightedEvenNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    MemLp (gaussianWeightedEvenNumerator μ t w U) 2 (stdGaussian E) := by
  have heq : gaussianWeightedEvenNumerator μ t w U =
      gaussianEvenPart (gaussianWeightedNumerator μ t w U) := by
    funext g
    exact gaussianWeightedEvenNumerator_eq_evenPart t g U w hUmeas hwmeas R W hR hW hUbound hwbound
  rw [heq]
  exact memLp_gaussianEvenPart _ _
    (memLp_two_bounded_gaussianWeightedNumerator t U w hUmeas hwmeas R W hR hW hUbound hwbound)

theorem memLp_two_bounded_gaussianWeightedOddNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    MemLp (gaussianWeightedOddNumerator μ t w U) 2 (stdGaussian E) := by
  have heq : gaussianWeightedOddNumerator μ t w U =
      gaussianOddPart (gaussianWeightedNumerator μ t w U) := by
    funext g
    exact gaussianWeightedOddNumerator_eq_oddPart t g U w hUmeas hwmeas R W hR hW hUbound hwbound
  rw [heq]
  exact memLp_gaussianOddPart _ _
    (memLp_two_bounded_gaussianWeightedNumerator t U w hUmeas hwmeas R W hR hW hUbound hwbound)

end BoundedScalarParity

end SqrtDiffusion.Posterior
