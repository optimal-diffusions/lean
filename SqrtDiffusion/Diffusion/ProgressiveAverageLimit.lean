import SqrtDiffusion.Diffusion.ProgressiveAverageBasic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Actual shrinking-window limits in spacetime

Sectionwise Lebesgue differentiation is converted to product-a.e. convergence
only after proving that the countable-sequence convergence event is measurable.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.ProgressiveAverage
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology
variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {a b K : ℝ}

/-- The source interval length divided by the strictly positive integer n+1. -/
def window (a b : ℝ) (n : ℕ) : ℝ := (b - a) / ((n : ℝ) + 1)

omit [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem window_pos (hab : a < b) (n : ℕ) : 0 < window a b n :=
  div_pos (sub_pos.mpr hab) (by positivity)

omit [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem tendsto_window (a b : ℝ) : Tendsto (window a b) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [mul_one_div, mul_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b - a)

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Backward quotients of the actual primitive, with their sign retained. -/
theorem ae_tendsto_backward (hab : a < b) (g : ℝ → Ω → E) (ω : Ω)
    (hg : Integrable (fun t => g t ω)) :
    ∀ᵐ t : ℝ, Tendsto (fun n => backward (window a b n) g t ω) atTop (𝓝 (g t ω)) := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with t ht
  have hw : Tendsto (fun n => -(window a b n)) atTop (𝓝[<] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_window a b).neg, ?_⟩
    exact Filter.Eventually.of_forall fun n => neg_neg_of_pos (window_pos hab n)
  have hd := (ht 0).tendsto_slope_zero_left.comp hw
  have he (n : ℕ) : (-(window a b n))⁻¹ •
      ((∫ u in 0..t + -(window a b n), g u ω) - ∫ u in 0..t, g u ω) =
      backward (window a b n) g t ω := by
    rw [intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable]
    rw [show t + -(window a b n) = t - window a b n by ring]
    rw [intervalIntegral.integral_symm]
    simp [backward]
  simpa only [Function.comp_def, he] using hd

omit [CompleteSpace E] in
theorem measurableSet_backward_convergence (a b : ℝ) (g : ℝ → Ω → E)
    (hg : Measurable (fun p : ℝ × Ω => g p.1 p.2)) (hab : a < b) :
    MeasurableSet {p : ℝ × Ω | Tendsto (fun n => backward (window a b n) g p.1 p.2)
      atTop (𝓝 (g p.1 p.2))} :=
  measurableSet_tendsto_fun (fun n => measurable_backward (window_pos hab n) g hg) hg

theorem ae_prod_tendsto_backward (hab : a < b) (μ : Measure Ω) [SFinite μ]
    (g : ℝ → Ω → E) (hg : Measurable (fun p : ℝ × Ω => g p.1 p.2))
    (hint : ∀ ω, Integrable (fun t => g t ω)) :
    ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ,
      Tendsto (fun n => backward (window a b n) g p.1 p.2) atTop (𝓝 (g p.1 p.2)) := by
  have hs := measurableSet_backward_convergence a b g hg hab
  apply (ae_prod_iff_ae_ae hs).2
  apply (ae_ae_comm hs).2
  exact Filter.Eventually.of_forall fun ω => (ae_tendsto_backward hab g ω (hint ω)).filter_mono
    ae_restrict_le

/-- Literal squared error on the actual time/sample product. -/
def squareError (δ : ℝ) (g : ℝ → Ω → E) (p : ℝ × Ω) : ℝ :=
  ‖backward δ g p.1 p.2 - g p.1 p.2‖ ^ 2

omit [CompleteSpace E] in
theorem measurable_squareError {δ : ℝ} (hδ : 0 < δ) (g : ℝ → Ω → E)
    (hg : Measurable (fun p : ℝ × Ω => g p.1 p.2)) : Measurable (squareError δ g) :=
  ((measurable_backward hδ g hg).sub hg).norm.pow_const 2

omit [MeasurableSpace Ω] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem squareError_bound {δ : ℝ} (hδ : 0 < δ) (g : ℝ → Ω → E)
    (hbound : ∀ t ω, ‖g t ω‖ ≤ K) (p : ℝ × Ω) : ‖squareError δ g p‖ ≤ 4 * K^2 := by
  have he : ‖backward δ g p.1 p.2 - g p.1 p.2‖ ≤ 2 * K := by
    calc
      _ ≤ ‖backward δ g p.1 p.2‖ + ‖g p.1 p.2‖ := norm_sub_le _ _
      _ ≤ K + K := add_le_add (backward_norm_le hδ g hbound _ _) (hbound _ _)
      _ = 2 * K := by ring
  rw [squareError, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (2 * K)^2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    _ = 4 * K^2 := by ring

omit [CompleteSpace E] in
theorem integrable_squareError (μ : Measure Ω) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (g : ℝ → Ω → E)
    (hg : Measurable (fun p : ℝ × Ω => g p.1 p.2))
    (hbound : ∀ t ω, ‖g t ω‖ ≤ K) :
    Integrable (squareError δ g) ((volume.restrict (Icc a b)).prod μ) := by
  apply (integrable_const (4 * K^2 : ℝ)).mono' (measurable_squareError hδ g hg).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => squareError_bound hδ g hbound p

omit [CompleteSpace E] in
theorem integral_squareError_prod (μ : Measure Ω) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (g : ℝ → Ω → E)
    (hg : Measurable (fun p : ℝ × Ω => g p.1 p.2))
    (hbound : ∀ t ω, ‖g t ω‖ ≤ K) :
    (∫ p, squareError δ g p ∂(volume.restrict (Icc a b)).prod μ) =
      ∫ t in Icc a b, ∫ ω, ‖backward δ g t ω - g t ω‖^2 ∂μ :=
  integral_prod _ (integrable_squareError μ hδ g hg hbound)

/-- Genuine dominated convergence of the squared norm on the finite product. -/
theorem tendsto_integral_squareError (hab : a < b) (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : ℝ → Ω → E) (hg : Measurable (fun p : ℝ × Ω => g p.1 p.2))
    (hint : ∀ ω, Integrable (fun t => g t ω)) (hbound : ∀ t ω, ‖g t ω‖ ≤ K) :
    Tendsto (fun n => ∫ p, squareError (window a b n) g p
      ∂(volume.restrict (Icc a b)).prod μ) atTop (𝓝 0) := by
  have hl := ae_prod_tendsto_backward hab μ g hg hint
  have hlim : ∀ᵐ p ∂(volume.restrict (Icc a b)).prod μ,
      Tendsto (fun n => squareError (window a b n) g p) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hl] with p hp
    simpa [squareError] using ((hp.sub_const (g p.1 p.2)).norm.pow 2)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := (volume.restrict (Icc a b)).prod μ) (fun _ => 4 * K^2)
    (fun n => (measurable_squareError (window_pos hab n) g hg).aestronglyMeasurable)
    (integrable_const _) (fun n => Filter.Eventually.of_forall fun p =>
      squareError_bound (window_pos hab n) g hbound p) hlim

/-- The iterated integral is identified by actual integrability, before taking limits. -/
theorem tendsto_iterated_squareError (hab : a < b) (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : ℝ → Ω → E) (hg : Measurable (fun p : ℝ × Ω => g p.1 p.2))
    (hint : ∀ ω, Integrable (fun t => g t ω)) (hbound : ∀ t ω, ‖g t ω‖ ≤ K) :
    Tendsto (fun n => ∫ t in Icc a b,
      ∫ ω, ‖backward (window a b n) g t ω - g t ω‖^2 ∂μ) atTop (𝓝 0) := by
  have he (n : ℕ) := integral_squareError_prod (a := a) (b := b) μ (window_pos hab n) g hg hbound
  simpa only [← he] using tendsto_integral_squareError hab μ g hg hint hbound

omit [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem singleton_time_measure (a : ℝ) : volume.restrict (Icc a a) = 0 := by simp

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem singleton_iterated_squareError (a : ℝ) (μ : Measure Ω)
    (δ : ℝ) (g : ℝ → Ω → E) :
    (∫ t in Icc a a, ∫ ω, ‖backward δ g t ω - g t ω‖^2 ∂μ) = 0 := by
  rw [singleton_time_measure]
  simp

end SqrtDiffusion.Diffusion.ProgressiveAverage
