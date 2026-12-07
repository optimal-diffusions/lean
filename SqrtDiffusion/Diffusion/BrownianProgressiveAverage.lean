import SqrtDiffusion.Diffusion.BrownianHistoryFiltration
import SqrtDiffusion.Diffusion.ProgressiveAverageAdapted
import SqrtDiffusion.Diffusion.ProgressiveAverageLimit

/-! # Backward averaging on the actual raw Brownian history

Only original progressiveness and the every-path bound are hypotheses. The
law, filtration, time extension and averaging operation are the literal ones.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter Brownian ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- Genuine Bochner average of the literal zero extension, on every raw history. -/
def brownianProgressiveAverage (δ : ℝ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (t : ℝ) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  backward δ (intervalZero θ) t ω

theorem brownianProgressiveAverage_section_integrable (hab : a ≤ b)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) (ω : H × VectorPath a b ι) :
    Integrable (fun t => intervalZero θ t ω) :=
  integrable_intervalZero θ (measurable_process _ hab θ hθ) hK hb ω

theorem brownianProgressiveAverage_window_integrable (hab : a ≤ b)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) (ω : H × VectorPath a b ι) (t δ : ℝ) :
    IntervalIntegrable (fun u => intervalZero θ u ω) volume (t-δ) t :=
  (brownianProgressiveAverage_section_integrable hab θ hθ hK hb ω).intervalIntegrable

theorem continuous_brownianProgressiveAverage (hab : a ≤ b)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) (δ : ℝ) (ω : H × VectorPath a b ι) :
    Continuous (fun t => brownianProgressiveAverage δ θ t ω) :=
  continuous_backward δ (intervalZero θ) ω
    (brownianProgressiveAverage_section_integrable hab θ hθ hK hb ω)

theorem measurable_brownianProgressiveAverage (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ) :
    Measurable (fun p : ℝ × (H × VectorPath a b ι) => brownianProgressiveAverage δ θ p.1 p.2) :=
  measurable_backward hδ _ (measurable_intervalZero θ (measurable_process _ hab θ hθ))

omit [MeasurableSpace H] in
theorem norm_brownianProgressiveAverage_le {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) (t : ℝ) (ω : H × VectorPath a b ι) :
    ‖brownianProgressiveAverage δ θ t ω‖ ≤ K :=
  backward_norm_le hδ _ (intervalZero_norm_le θ hK hb) t ω

theorem measurable_brownianProgressiveAverage_at (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ) (t : Icc a b) :
    Measurable[brownianHistoryFiltration hab t] (fun ω => brownianProgressiveAverage δ θ t ω) :=
  measurable_backward_at _ hδ θ hθ t

theorem stronglyAdapted_brownianProgressiveAverage (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ) :
    StronglyAdapted (brownianHistoryFiltration hab) (fun t ω => brownianProgressiveAverage δ θ t ω) :=
  stronglyAdapted_backward _ hδ θ hθ

theorem isStronglyProgressive_brownianProgressiveAverage (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) :
    IsStronglyProgressive (brownianHistoryFiltration hab) (fun t ω => brownianProgressiveAverage δ θ t ω) :=
  stronglyProgressive_backward _ hab hδ θ hθ hK hb

theorem isProgressive_brownianProgressiveAverage (hab : a ≤ b) {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) :
    IsProgressive (brownianHistoryFiltration hab) (fun t ω => brownianProgressiveAverage δ θ t ω) :=
  (isStronglyProgressive_brownianProgressiveAverage hab hδ θ hθ hK hb).isProgressive

omit [MeasurableSpace H] in
theorem brownianProgressiveAverage_initial {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι) (ω : H × VectorPath a b ι) :
    brownianProgressiveAverage δ θ a ω = 0 := backward_intervalZero_initial hδ θ ω

/-- The actual spacetime error is integrable; its real integral is not totalized evidence. -/
theorem integrable_brownianProgressiveAverage_error (hab : a ≤ b) (μ : Measure H)
    [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) :
    Integrable (fun p : ℝ × (H × VectorPath a b ι) =>
      ‖brownianProgressiveAverage δ θ p.1 p.2 - intervalZero θ p.1 p.2‖^2)
      ((volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) :=
  integrable_squareError (μ.prod (vectorPathLaw hab ι)) hδ _
    (measurable_intervalZero θ (measurable_process _ hab θ hθ)) (intervalZero_norm_le θ hK hb)

/-- Product and iterated integrals agree by genuine squared-error integrability. -/
theorem integral_brownianProgressiveAverage_error (hab : a ≤ b) (μ : Measure H)
    [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ)
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) :
    (∫ p, ‖brownianProgressiveAverage δ θ p.1 p.2 - intervalZero θ p.1 p.2‖^2
      ∂(volume.restrict (Icc a b)).prod (μ.prod (vectorPathLaw hab ι))) =
    ∫ t in Icc a b, ∫ ω, ‖brownianProgressiveAverage δ θ t ω - intervalZero θ t ω‖^2
      ∂μ.prod (vectorPathLaw hab ι) :=
  integral_prod _ (integrable_brownianProgressiveAverage_error hab μ hδ θ hθ hK hb)

/-- Full actual-history spacetime L2 convergence, including the zero-duration case. -/
theorem tendsto_brownianProgressiveAverage_error (hab : a ≤ b) (μ : Measure H)
    [IsFiniteMeasure μ]
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K) (hb : ∀ t ω, ‖θ t ω‖ ≤ K) :
    Tendsto (fun n => ∫ t in Icc a b,
      ∫ ω, ‖brownianProgressiveAverage (window a b n) θ t ω - intervalZero θ t ω‖^2
        ∂μ.prod (vectorPathLaw hab ι)) atTop (𝓝 0) := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact tendsto_iterated_squareError hlt (μ.prod (vectorPathLaw hab ι)) _
      (measurable_intervalZero θ (measurable_process _ hab θ hθ))
      (brownianProgressiveAverage_section_integrable hab θ hθ hK hb)
      (intervalZero_norm_le θ hK hb)
  · simpa only [brownianProgressiveAverage, singleton_iterated_squareError] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

omit [MeasurableSpace H] in
theorem brownianProgressiveAverage_original_value
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (t : Icc a b) (ω : H × VectorPath a b ι) : intervalZero θ t ω = θ t ω :=
  intervalZero_of_mem θ t ω

end SqrtDiffusion.Diffusion
