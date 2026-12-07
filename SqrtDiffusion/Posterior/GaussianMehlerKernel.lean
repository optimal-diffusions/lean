import SqrtDiffusion.Posterior.GaussianBoundedReplica

/-! # Bounded posterior numerators and Mehler integration

Measurability and square integrability are proved independently of the
value of totalized Gaussian square integrals.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Gaussian exponential norm growth is integrable; used only for Fubini prerequisites. -/
theorem integrable_exp_norm_stdGaussian (K : ℝ) :
    Integrable (fun g : E => Real.exp (K * ‖g‖)) (stdGaussian E) := by
  obtain ⟨c, hc, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  have hbound (g : E) : K * ‖g‖ ≤ c * ‖g‖ ^ 2 + K ^ 2 / (4 * c) := by
    have hm : (K * ‖g‖ - c * ‖g‖ ^ 2) * (4 * c) ≤ K ^ 2 := by
      nlinarith [sq_nonneg (2 * c * ‖g‖ - K)]
    have hd := (le_div_iff₀ (by positivity : 0 < 4 * c)).mpr hm
    linarith
  refine (hi.const_mul (Real.exp (K ^ 2 / (4 * c)))).mono' (by fun_prop) ?_
  exact Filter.Eventually.of_forall fun g => by
    change ‖Real.exp (K * ‖g‖)‖ ≤ Real.exp (K ^ 2 / (4 * c)) * Real.exp (c * ‖g‖ ^ 2)
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hbound g])

theorem memLp_two_exp_norm_stdGaussian (K : ℝ) :
    MemLp (fun g : E => Real.exp (K * ‖g‖)) 2 (stdGaussian E) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have heq (g : E) : (Real.exp (K * ‖g‖)) ^ 2 = Real.exp ((2 * K) * ‖g‖) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [heq] using integrable_exp_norm_stdGaussian (E := E) (2 * K)

theorem integrable_norm_mul_exp_norm_stdGaussian (K : ℝ) :
    Integrable (fun g : E => ‖g‖ * Real.exp (K * ‖g‖)) (stdGaussian E) := by
  have hnorm : MemLp (fun g : E => ‖g‖) 2 (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm
  exact hnorm.integrable_mul (memLp_two_exp_norm_stdGaussian K)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise likelihood growth, separate from the dimension-free Gaussian integration bounds. -/
theorem norm_gaussianExponential_le (t R : ℝ) (_hR : 0 ≤ R) (g u : E) (hu : ‖u‖ ≤ R) :
    ‖gaussianExponential t g u‖ ≤ Real.exp (|t| * R * ‖g‖) := by
  rw [gaussianExponential, Real.norm_eq_abs, Real.abs_exp]
  apply Real.exp_le_exp.mpr
  have hlin : t * ⟪u, g⟫ ≤ |t| * R * ‖g‖ := by
    calc
      _ ≤ |t * ⟪u, g⟫| := le_abs_self _
      _ = |t| * |⟪u, g⟫| := abs_mul _ _
      _ ≤ |t| * (‖u‖ * ‖g‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu (norm_nonneg g)) (abs_nonneg t)
  have hnonneg : 0 ≤ t ^ 2 * ‖u‖ ^ 2 / 2 := by positivity
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_gaussianTraceExponential_le (t R : ℝ) (hR : 0 ≤ R) (g u : E) (hu : ‖u‖ ≤ R) :
    ‖gaussianTraceExponential t g u‖ ≤
      (R ^ 2 + (R / |t|) * ‖g‖) * Real.exp (|t| * R * ‖g‖) := by
  have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u]
  have hinner : |⟪u, g⟫| ≤ R * ‖g‖ := by
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have hpoly : ‖⟪u, g⟫ / t - ‖u‖ ^ 2‖ ≤ R ^ 2 + (R / |t|) * ‖g‖ := by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |⟪u, g⟫ / t| + |‖u‖ ^ 2| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (⟪u, g⟫ / t) 0 (‖u‖ ^ 2)
      _ = |⟪u, g⟫| / |t| + ‖u‖ ^ 2 := by rw [abs_div, abs_of_nonneg (sq_nonneg ‖u‖)]
      _ ≤ (R * ‖g‖) / |t| + R ^ 2 :=
        add_le_add (div_le_div_of_nonneg_right hinner (abs_nonneg _)) hsq
      _ = _ := by ring
  rw [gaussianTraceExponential, norm_mul]
  exact mul_le_mul hpoly (norm_gaussianExponential_le t R hR g u hu) (norm_nonneg _)
    (by positivity)

/-- A measurable bounded-signal kernel with explicit elementary Gaussian growth
is jointly integrable after any fixed affine Gaussian mixing. -/
theorem integrable_bounded_gaussianAffineKernel (K : E → E → ℝ)
    (hKmeas : Measurable (fun z : E × E => K z.1 z.2))
    (A B C R W : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hKbound : ∀ g u, ‖u‖ ≤ R → ‖K g u‖ ≤ (A + B * ‖g‖) * Real.exp (C * ‖g‖))
    (ρ σ : ℝ) (g : E) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun z : E × Ω => w z.2 * K (ρ • g + σ • z.1) (U z.2))
      ((stdGaussian E).prod μ) := by
  let S := |ρ| * ‖g‖
  let T := |σ|
  let A' := A + B * S
  let B' := B * T
  let C' := C * T
  let D := W * Real.exp (C * S)
  let f := fun z : E × Ω => w z.2 * K (ρ • g + σ • z.1) (U z.2)
  have hmeas : Measurable f := by
    have hk : Measurable (fun z : E × Ω => K (ρ • g + σ • z.1) (U z.2)) :=
      hKmeas.comp (f := fun z : E × Ω => (ρ • g + σ • z.1, U z.2)) (by fun_prop)
    exact (hwmeas.comp measurable_snd).mul hk
  have hi : Integrable (fun h : E => D * ((A' + B' * ‖h‖) * Real.exp (C' * ‖h‖)))
      (stdGaussian E) := by
    have hi0 := ((integrable_exp_norm_stdGaussian (E := E) C').const_mul A').add
      ((integrable_norm_mul_exp_norm_stdGaussian (E := E) C').const_mul B')
    convert hi0.const_mul D using 1
    funext h
    dsimp only [Pi.add_apply]
    ring
  have hijoint : Integrable (fun z : E × Ω =>
      D * ((A' + B' * ‖z.1‖) * Real.exp (C' * ‖z.1‖))) ((stdGaussian E).prod μ) := by
    simpa only [mul_one] using hi.mul_prod (integrable_const (μ := μ) (1 : ℝ))
  refine hijoint.mono' hmeas.aestronglyMeasurable ?_
  have hU : ∀ᵐ z ∂(stdGaussian E).prod μ, ‖U z.2‖ ≤ R :=
    (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ)).tendsto_ae.eventually hUbound
  have hw : ∀ᵐ z ∂(stdGaussian E).prod μ, |w z.2| ≤ W :=
    (quasiMeasurePreserving_snd (μ := stdGaussian E) (ν := μ)).tendsto_ae.eventually hwbound
  filter_upwards [hU, hw] with z hUz hwz
  have hn : ‖ρ • g + σ • z.1‖ ≤ S + T * ‖z.1‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, S, T] using norm_add_le (ρ • g) (σ • z.1)
  have hp : A + B * ‖ρ • g + σ • z.1‖ ≤ A' + B' * ‖z.1‖ := by
    calc
      _ ≤ A + B * (S + T * ‖z.1‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hB)
      _ = _ := by dsimp [A', B']; ring
  have he : Real.exp (C * ‖ρ • g + σ • z.1‖) ≤
      Real.exp (C * S) * Real.exp (C' * ‖z.1‖) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ C * (S + T * ‖z.1‖) := mul_le_mul_of_nonneg_left hn hC
      _ = _ := by dsimp [C']; ring
  change ‖w z.2 * K (ρ • g + σ • z.1) (U z.2)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  calc
    _ ≤ W * ((A + B * ‖ρ • g + σ • z.1‖) * Real.exp (C * ‖ρ • g + σ • z.1‖)) :=
      mul_le_mul hwz (hKbound _ _ hUz) (norm_nonneg _) hW
    _ ≤ W * ((A' + B' * ‖z.1‖) * (Real.exp (C * S) * Real.exp (C' * ‖z.1‖))) := by
      apply mul_le_mul_of_nonneg_left _ hW
      apply mul_le_mul hp he (Real.exp_pos _).le
      dsimp [A', B', S, T]
      positivity
    _ = _ := by dsimp [D]; ring

theorem measurable_gaussianWeightedNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w) :
    Measurable (gaussianWeightedNumerator μ t w U) := by
  have hf : StronglyMeasurable (fun z : E × Ω =>
      w z.2 * gaussianExponential t z.1 (U z.2)) := by
    unfold gaussianExponential
    fun_prop
  exact hf.integral_prod_right'.measurable

theorem measurable_gaussianWeightedTraceNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w) :
    Measurable (gaussianWeightedTraceNumerator μ t w U) := by
  have hf : StronglyMeasurable (fun z : E × Ω =>
      w z.2 * gaussianTraceExponential t z.1 (U z.2)) := by
    unfold gaussianTraceExponential gaussianExponential
    fun_prop
  exact hf.integral_prod_right'.measurable

/-- Bounded posterior numerators have an integrable square by joint Fubini. -/
theorem memLp_two_bounded_gaussianWeightedNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    MemLp (gaussianWeightedNumerator μ t w U) 2 (stdGaussian E) := by
  apply (memLp_two_iff_integrable_sq
    (measurable_gaussianWeightedNumerator t U w hUmeas hwmeas).aestronglyMeasurable).mpr
  have hjoint := integrable_bounded_gaussianReplica t U w hUmeas hwmeas R W hR hW
    hUbound hwbound
  have hi := hjoint.integral_prod_left
  have heq (g : E) : (∫ ω : Ω × Ω,
      (w ω.1 * gaussianExponential t g (U ω.1)) *
        (w ω.2 * gaussianExponential t g (U ω.2)) ∂μ.prod μ) =
      (gaussianWeightedNumerator μ t w U g) ^ 2 := by
    rw [integral_prod_mul (fun ω => w ω * gaussianExponential t g (U ω))
      (fun ω => w ω * gaussianExponential t g (U ω))]
    simp only [gaussianWeightedNumerator, pow_two]
  simpa only [heq] using hi

theorem memLp_two_bounded_gaussianWeightedTraceNumerator (t : ℝ) (ht : t ≠ 0)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    MemLp (gaussianWeightedTraceNumerator μ t w U) 2 (stdGaussian E) := by
  apply (memLp_two_iff_integrable_sq
    (measurable_gaussianWeightedTraceNumerator t U w hUmeas hwmeas).aestronglyMeasurable).mpr
  have hjoint := integrable_bounded_gaussianTraceReplica t ht U w hUmeas hwmeas
    R W hR hW hUbound hwbound
  have hi := hjoint.integral_prod_left
  have heq (g : E) : (∫ ω : Ω × Ω,
      (w ω.1 * gaussianTraceExponential t g (U ω.1)) *
        (w ω.2 * gaussianTraceExponential t g (U ω.2)) ∂μ.prod μ) =
      (gaussianWeightedTraceNumerator μ t w U g) ^ 2 := by
    rw [integral_prod_mul (fun ω => w ω * gaussianTraceExponential t g (U ω))
      (fun ω => w ω * gaussianTraceExponential t g (U ω))]
    simp only [gaussianWeightedTraceNumerator, pow_two]
  simpa only [heq] using hi

theorem integrable_bounded_gaussianExponential_affine (t ρ σ : ℝ) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun z : E × Ω => w z.2 * gaussianExponential t (ρ • g + σ • z.1) (U z.2))
      ((stdGaussian E).prod μ) := by
  apply integrable_bounded_gaussianAffineKernel (gaussianExponential t)
    (by unfold gaussianExponential; fun_prop) 1 0 (|t| * R) R W (by positivity)
    (by positivity) (by positivity) hW
    (fun x u hu => by simpa only [zero_mul, add_zero, one_mul] using
      norm_gaussianExponential_le t R hR x u hu) ρ σ g U w hUmeas hwmeas hUbound hwbound

theorem integrable_bounded_gaussianTraceExponential_affine (t ρ σ : ℝ) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun z : E × Ω => w z.2 * gaussianTraceExponential t
      (ρ • g + σ • z.1) (U z.2)) ((stdGaussian E).prod μ) := by
  apply integrable_bounded_gaussianAffineKernel (gaussianTraceExponential t)
    (by unfold gaussianTraceExponential gaussianExponential; fun_prop)
    (R ^ 2) (R / |t|) (|t| * R) R W (by positivity) (by positivity) (by positivity) hW
    (fun x u hu => norm_gaussianTraceExponential_le t R hR x u hu)
    ρ σ g U w hUmeas hwmeas hUbound hwbound

/-- Every fixed Gaussian observation has an integrable bounded-signal section. -/
theorem integrable_bounded_gaussianNumerator_section (t : ℝ) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun ω => w ω * gaussianExponential t g (U ω)) μ := by
  refine (integrable_const (W * Real.exp (|t| * R * ‖g‖))).mono'
    (by unfold gaussianExponential; fun_prop) ?_
  filter_upwards [hUbound, hwbound] with ω hu hw
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hw (norm_gaussianExponential_le t R hR g (U ω) hu) (norm_nonneg _) hW

theorem integrable_bounded_gaussianTraceNumerator_section (t : ℝ) (g : E)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun ω => w ω * gaussianTraceExponential t g (U ω)) μ := by
  refine (integrable_const (W * ((R ^ 2 + (R / |t|) * ‖g‖) *
    Real.exp (|t| * R * ‖g‖)))).mono'
    (by unfold gaussianTraceExponential gaussianExponential; fun_prop) ?_
  filter_upwards [hUbound, hwbound] with ω hu hw
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hw (norm_gaussianTraceExponential_le t R hR g (U ω) hu) (norm_nonneg _) hW

/-- Mehler averaging commutes with the actual bounded posterior numerator integral. -/
theorem integral_bounded_gaussianWeightedNumerator_mehler (t ρ σ : ℝ)
    (hrotation : ρ ^ 2 + σ ^ 2 = 1) (g : E) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    ∫ h, gaussianWeightedNumerator μ t w U (ρ • g + σ • h) ∂stdGaussian E =
      gaussianWeightedNumerator μ (t * ρ) w U g := by
  unfold gaussianWeightedNumerator
  rw [integral_integral_swap (integrable_bounded_gaussianExponential_affine t ρ σ g
    U w hUmeas hwmeas R W hR hW hUbound hwbound)]
  simp_rw [integral_const_mul, integral_gaussianExponential_mehler t ρ σ hrotation]

/-- The anchor weight stays fixed while the polynomial numerator gains the factor `ρ²`. -/
theorem integral_bounded_gaussianWeightedTraceNumerator_mehler (t ρ σ : ℝ)
    (ht : t ≠ 0) (hρ : ρ ≠ 0) (hrotation : ρ ^ 2 + σ ^ 2 = 1)
    (g : E) (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    ∫ h, gaussianWeightedTraceNumerator μ t w U (ρ • g + σ • h) ∂stdGaussian E =
      ρ ^ 2 * gaussianWeightedTraceNumerator μ (t * ρ) w U g := by
  unfold gaussianWeightedTraceNumerator
  rw [integral_integral_swap (integrable_bounded_gaussianTraceExponential_affine t ρ σ g
    U w hUmeas hwmeas R W hR hW hUbound hwbound)]
  simp_rw [integral_const_mul, integral_gaussianTraceExponential_mehler t ρ σ ht hρ hrotation]
  have heq (ω : Ω) : w ω * (ρ ^ 2 * gaussianTraceExponential (t * ρ) g (U ω)) =
      ρ ^ 2 * (w ω * gaussianTraceExponential (t * ρ) g (U ω)) := by ring
  simp_rw [heq]
  rw [integral_const_mul]

end SqrtDiffusion.Posterior
