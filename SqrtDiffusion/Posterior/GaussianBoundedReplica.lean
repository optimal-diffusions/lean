import SqrtDiffusion.Posterior.GaussianReplica
import SqrtDiffusion.Posterior.GaussianTraceKernel

/-! # Joint integrability of bounded-signal Gaussian replicas

The bounds integrate the Gaussian variable first. No pointwise bound involving
the norm of the full Gaussian vector, and no dimension factor, is used.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Posterior

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Polynomial trace likelihoods have a genuine integrable square. -/
theorem integrable_gaussianTraceExponential_sq (t : ℝ) (u : E) :
    Integrable (fun g => (gaussianTraceExponential t g u) ^ 2) (stdGaussian E) := by
  have hset : integrableExpSet (fun g : E => ⟪u, g⟫) (stdGaussian E) = Set.univ := by
    ext s
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact integrable_exp_inner_stdGaussian u s
  have hp (n : ℕ) := integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (X := fun g : E => ⟪u, g⟫) (μ := stdGaussian E) (v := 2 * t)
    (by rw [hset]; simp) n
  have hp0 := hp 0
  have hp1 := hp 1
  simp only [pow_zero, one_mul] at hp0
  simp only [pow_one] at hp1
  have hexp (g : E) : (gaussianExponential t g u) ^ 2 =
      Real.exp ((2 * t) * ⟪u, g⟫) / Real.exp (t ^ 2 * ‖u‖ ^ 2) := by
    unfold gaussianExponential
    rw [pow_two, ← Real.exp_add]
    have heq : (t * ⟪u, g⟫ - t ^ 2 * ‖u‖ ^ 2 / 2) +
        (t * ⟪u, g⟫ - t ^ 2 * ‖u‖ ^ 2 / 2) =
        (2 * t) * ⟪u, g⟫ - t ^ 2 * ‖u‖ ^ 2 := by ring
    rw [heq, Real.exp_sub]
  have heq (g : E) : (gaussianTraceExponential t g u) ^ 2 =
      ((⟪u, g⟫ ^ 2 * Real.exp ((2 * t) * ⟪u, g⟫)) / t ^ 2 -
        (2 * ‖u‖ ^ 2 / t) * (⟪u, g⟫ * Real.exp ((2 * t) * ⟪u, g⟫)) +
        ‖u‖ ^ 4 * Real.exp ((2 * t) * ⟪u, g⟫)) / Real.exp (t ^ 2 * ‖u‖ ^ 2) := by
    unfold gaussianTraceExponential
    rw [mul_pow, hexp]
    simp only [div_eq_mul_inv]
    ring
  simp_rw [heq]
  exact (((hp 2).div_const (t ^ 2)).sub (hp1.const_mul (2 * ‖u‖ ^ 2 / t)) |>.add
    (hp0.const_mul (‖u‖ ^ 4))).div_const _

theorem memLp_two_gaussianTraceExponential (t : ℝ) (u : E) :
    MemLp (fun g => gaussianTraceExponential t g u) 2 (stdGaussian E) := by
  apply (memLp_two_iff_integrable_sq (by
    unfold gaussianTraceExponential gaussianExponential
    fun_prop)).mpr
  exact integrable_gaussianTraceExponential_sq t u

theorem integrable_gaussianTraceExponential_mul (t : ℝ) (u v : E) :
    Integrable (fun g => gaussianTraceExponential t g u * gaussianTraceExponential t g v)
      (stdGaussian E) :=
  (memLp_two_gaussianTraceExponential t u).integrable_mul
    (memLp_two_gaussianTraceExponential t v)

/-- Gaussian integration of the absolute trace product has a dimension-free bound. -/
theorem integral_norm_gaussianTraceExponential_mul_le (t : ℝ) (ht : t ≠ 0)
    (R : ℝ) (hR : 0 ≤ R) (u v : E) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ∫ g, ‖gaussianTraceExponential t g u * gaussianTraceExponential t g v‖ ∂stdGaussian E ≤
      Real.exp (t ^ 2 * R ^ 2) * (R ^ 2 / t ^ 2 + (R ^ 2) ^ 2) := by
  have hdiag (x : E) : ∫ g, (gaussianTraceExponential t g x) ^ 2 ∂stdGaussian E =
      Real.exp (t ^ 2 * ‖x‖ ^ 2) * (‖x‖ ^ 2 / t ^ 2 + (‖x‖ ^ 2) ^ 2) := by
    have h := integral_gaussianTraceExponential_mul t ht x x
    rw [real_inner_self_eq_norm_sq] at h
    simpa only [pow_two] using h
  have hdiagle (x : E) (hx : ‖x‖ ≤ R) :
      Real.exp (t ^ 2 * ‖x‖ ^ 2) * (‖x‖ ^ 2 / t ^ 2 + (‖x‖ ^ 2) ^ 2) ≤
      Real.exp (t ^ 2 * R ^ 2) * (R ^ 2 / t ^ 2 + (R ^ 2) ^ 2) := by
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    apply mul_le_mul
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq (sq_nonneg t))
    · apply add_le_add
      · exact div_le_div_of_nonneg_right hsq (sq_nonneg t)
      · nlinarith [sq_nonneg ‖x‖, sq_nonneg R]
    · positivity
    · exact (Real.exp_pos _).le
  have hyoung : (∫ g, ‖gaussianTraceExponential t g u * gaussianTraceExponential t g v‖
      ∂stdGaussian E) ≤
      ((∫ g, (gaussianTraceExponential t g u) ^ 2 ∂stdGaussian E) +
        (∫ g, (gaussianTraceExponential t g v) ^ 2 ∂stdGaussian E)) / 2 := by
    calc
      _ ≤ ∫ g, ((gaussianTraceExponential t g u) ^ 2 +
          (gaussianTraceExponential t g v) ^ 2) / 2 ∂stdGaussian E := by
        apply integral_mono_ae (integrable_gaussianTraceExponential_mul t u v).norm
          (((integrable_gaussianTraceExponential_sq t u).add
            (integrable_gaussianTraceExponential_sq t v)).div_const 2)
        exact Filter.Eventually.of_forall fun g => by
          change ‖gaussianTraceExponential t g u * gaussianTraceExponential t g v‖ ≤
            ((gaussianTraceExponential t g u) ^ 2 + (gaussianTraceExponential t g v) ^ 2) / 2
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|gaussianTraceExponential t g u| -
            |gaussianTraceExponential t g v|), sq_abs (gaussianTraceExponential t g u),
            sq_abs (gaussianTraceExponential t g v)]
      _ = _ := by
        rw [integral_div, integral_add (integrable_gaussianTraceExponential_sq t u)
          (integrable_gaussianTraceExponential_sq t v)]
  rw [hdiag u, hdiag v] at hyoung
  linarith [hdiagle u hu, hdiagle v hv]

/-- Bounded signal and signed weight discharge the joint Fubini hypothesis. -/
theorem integrable_bounded_gaussianReplica (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun z : E × (Ω × Ω) =>
      (w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianExponential t z.1 (U z.2.2)))
      ((stdGaussian E).prod (μ.prod μ)) := by
  let f := fun z : E × (Ω × Ω) =>
    (w z.2.1 * gaussianExponential t z.1 (U z.2.1)) *
      (w z.2.2 * gaussianExponential t z.1 (U z.2.2))
  have hmeas : Measurable f := by
    dsimp [f]
    unfold gaussianExponential
    fun_prop
  have hnorm (p : Ω × Ω) : ∫ g, ‖f (g, p)‖ ∂stdGaussian E =
      |w p.1 * w p.2| * Real.exp (t ^ 2 * ⟪U p.1, U p.2⟫) := by
    have heq (g : E) : ‖f (g, p)‖ = |w p.1 * w p.2| *
        (gaussianExponential t g (U p.1) * gaussianExponential t g (U p.2)) := by
      dsimp [f]
      simp only [abs_mul, gaussianExponential, Real.abs_exp]
      ring
    simp_rw [heq]
    rw [integral_const_mul, integral_gaussianExponential_mul]
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun p => by
      have heq (g : E) : f (g, p) = (w p.1 * w p.2) *
          (gaussianExponential t g (U p.1) * gaussianExponential t g (U p.2)) := by
        dsimp [f]
        ring
      simp_rw [heq]
      exact (integrable_gaussianExponential_mul t (U p.1) (U p.2)).const_mul _
  · have hnmeas : AEStronglyMeasurable (fun p => ∫ g, ‖f (g, p)‖ ∂stdGaussian E)
        (μ.prod μ) := by
      simp_rw [hnorm]
      fun_prop
    refine (integrable_const (W ^ 2 * Real.exp (t ^ 2 * R ^ 2))).mono' hnmeas ?_
    have hU1 : ∀ᵐ p ∂μ.prod μ, ‖U p.1‖ ≤ R :=
      (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hUbound
    have hU2 : ∀ᵐ p ∂μ.prod μ, ‖U p.2‖ ≤ R :=
      (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hUbound
    have hw1 : ∀ᵐ p ∂μ.prod μ, |w p.1| ≤ W :=
      (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
    have hw2 : ∀ᵐ p ∂μ.prod μ, |w p.2| ≤ W :=
      (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
    filter_upwards [hU1, hU2, hw1, hw2] with p h1 h2 h3 h4
    rw [hnorm, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    have hweight : |w p.1 * w p.2| ≤ W ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul h3 h4 (abs_nonneg _) hW
    have hinner : ⟪U p.1, U p.2⟫ ≤ R ^ 2 := by
      exact (real_inner_le_norm _ _).trans (by
        simpa only [pow_two] using mul_le_mul h1 h2 (norm_nonneg _) hR)
    exact mul_le_mul hweight (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hinner
      (sq_nonneg t))) (Real.exp_pos _).le (sq_nonneg W)

/-- The trace polynomial replicas also satisfy joint absolute integrability. -/
theorem integrable_bounded_gaussianTraceReplica (t : ℝ) (ht : t ≠ 0)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    Integrable (fun z : E × (Ω × Ω) =>
      (w z.2.1 * gaussianTraceExponential t z.1 (U z.2.1)) *
        (w z.2.2 * gaussianTraceExponential t z.1 (U z.2.2)))
      ((stdGaussian E).prod (μ.prod μ)) := by
  let f := fun z : E × (Ω × Ω) =>
    (w z.2.1 * gaussianTraceExponential t z.1 (U z.2.1)) *
      (w z.2.2 * gaussianTraceExponential t z.1 (U z.2.2))
  have hmeas : Measurable f := by
    dsimp [f]
    unfold gaussianTraceExponential gaussianExponential
    fun_prop
  have hnorm (p : Ω × Ω) : (∫ g, ‖f (g, p)‖ ∂stdGaussian E) =
      |w p.1 * w p.2| * ∫ g, ‖gaussianTraceExponential t g (U p.1) *
        gaussianTraceExponential t g (U p.2)‖ ∂stdGaussian E := by
    have heq (g : E) : ‖f (g, p)‖ = |w p.1 * w p.2| *
        ‖gaussianTraceExponential t g (U p.1) * gaussianTraceExponential t g (U p.2)‖ := by
      dsimp [f]
      simp only [abs_mul]
      ring
    simp_rw [heq]
    rw [integral_const_mul]
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall fun p => by
      have heq (g : E) : f (g, p) = (w p.1 * w p.2) *
          (gaussianTraceExponential t g (U p.1) * gaussianTraceExponential t g (U p.2)) := by
        dsimp [f]
        ring
      simp_rw [heq]
      exact (integrable_gaussianTraceExponential_mul t (U p.1) (U p.2)).const_mul _
  · have hnmeas : AEStronglyMeasurable (fun p => ∫ g, ‖f (g, p)‖ ∂stdGaussian E)
        (μ.prod μ) := hmeas.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    refine (integrable_const (W ^ 2 * (Real.exp (t ^ 2 * R ^ 2) *
      (R ^ 2 / t ^ 2 + (R ^ 2) ^ 2)))).mono' hnmeas ?_
    have hU1 : ∀ᵐ p ∂μ.prod μ, ‖U p.1‖ ≤ R :=
      (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hUbound
    have hU2 : ∀ᵐ p ∂μ.prod μ, ‖U p.2‖ ≤ R :=
      (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hUbound
    have hw1 : ∀ᵐ p ∂μ.prod μ, |w p.1| ≤ W :=
      (quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
    have hw2 : ∀ᵐ p ∂μ.prod μ, |w p.2| ≤ W :=
      (quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hwbound
    filter_upwards [hU1, hU2, hw1, hw2] with p h1 h2 h3 h4
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm]
    have hweight : |w p.1 * w p.2| ≤ W ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul h3 h4 (abs_nonneg _) hW
    exact mul_le_mul hweight (integral_norm_gaussianTraceExponential_mul_le t ht R hR
      (U p.1) (U p.2) h1 h2) (integral_nonneg fun _ => norm_nonneg _) (sq_nonneg W)

/-- Bounded arbitrary-law scalar replicas require no remaining Fubini premise. -/
theorem integral_sq_bounded_gaussianWeightedNumerator (t : ℝ) (U : Ω → E) (w : Ω → ℝ)
    (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    ∫ g, (gaussianWeightedNumerator μ t w U g) ^ 2 ∂stdGaussian E =
      ∫ ω, (w ω.1 * w ω.2) * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) ∂μ.prod μ :=
  integral_sq_gaussianWeightedNumerator μ t w U
    (integrable_bounded_gaussianReplica t U w hUmeas hwmeas R W hR hW hUbound hwbound)

/-- Scalar posterior integral of the polynomial trace likelihood. -/
def gaussianWeightedTraceNumerator (μ : Measure Ω) (t : ℝ) (w : Ω → ℝ)
    (U : Ω → E) (g : E) : ℝ := ∫ ω, w ω * gaussianTraceExponential t g (U ω) ∂μ

/-- Exact arbitrary-law trace replica formula with all Fubini hypotheses discharged. -/
theorem integral_sq_bounded_gaussianWeightedTraceNumerator (t : ℝ) (ht : t ≠ 0)
    (U : Ω → E) (w : Ω → ℝ) (hUmeas : Measurable U) (hwmeas : Measurable w)
    (R W : ℝ) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (hUbound : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ R) (hwbound : ∀ᵐ ω ∂μ, |w ω| ≤ W) :
    ∫ g, (gaussianWeightedTraceNumerator μ t w U g) ^ 2 ∂stdGaussian E =
      ∫ ω, (w ω.1 * w ω.2) * Real.exp (t ^ 2 * ⟪U ω.1, U ω.2⟫) *
        (⟪U ω.1, U ω.2⟫ / t ^ 2 + ⟪U ω.1, U ω.2⟫ ^ 2) ∂μ.prod μ := by
  have hjoint := integrable_bounded_gaussianTraceReplica t ht U w hUmeas hwmeas
    R W hR hW hUbound hwbound
  have heq (g : E) : (gaussianWeightedTraceNumerator μ t w U g) ^ 2 =
      ∫ ω, (w ω.1 * gaussianTraceExponential t g (U ω.1)) *
        (w ω.2 * gaussianTraceExponential t g (U ω.2)) ∂μ.prod μ := by
    rw [integral_prod_mul (fun ω => w ω * gaussianTraceExponential t g (U ω))
      (fun ω => w ω * gaussianTraceExponential t g (U ω))]
    simp only [gaussianWeightedTraceNumerator, pow_two]
  simp_rw [heq]
  rw [integral_integral_swap hjoint]
  apply integral_congr_ae
  filter_upwards [] with ω
  have hfactor (g : E) :
      (w ω.1 * gaussianTraceExponential t g (U ω.1)) *
          (w ω.2 * gaussianTraceExponential t g (U ω.2)) =
        (w ω.1 * w ω.2) *
          (gaussianTraceExponential t g (U ω.1) * gaussianTraceExponential t g (U ω.2)) := by
    ring
  simp_rw [hfactor]
  rw [integral_const_mul, integral_gaussianTraceExponential_mul t ht]
  ring

end SqrtDiffusion.Posterior
