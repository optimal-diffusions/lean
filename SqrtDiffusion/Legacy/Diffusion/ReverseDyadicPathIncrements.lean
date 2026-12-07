import SqrtDiffusion.Legacy.Diffusion.DyadicPathIncrements
import SqrtDiffusion.Diffusion.ReversePathMoments

/-! # Vanishing maximal increments of the actual constructed reverse path

The original finite labelled Brownian product measure is preserved. No path
moment, normalized retained history, or current-law equality is assumed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Filter Brownian
open scoped Topology ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseDyadicMaxIncrement (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) : ℝ :=
  dyadicPathMaxIncrement s t hst n (reverseHistoryPath prior hD hm heta hab x ω)

omit [MeasurableSpace H] in
theorem reverseDyadicMaxIncrement_nonneg (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) : 0 ≤ reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω :=
  dyadicPathMaxIncrement_nonneg s t hst n _

omit [MeasurableSpace H] in
theorem norm_reverseDyadicStateIncrement_le (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) (k : Fin (2^n)) :
    ‖reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.succ) ω-
      reverseHistoryValue prior hD hm heta hab x (dyadicMeshTime s t hst n k.castSucc) ω‖ ≤
      reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω :=
  norm_dyadicPathIncrement_le s t hst n _ k

omit [MeasurableSpace H] in
theorem tendsto_reverseDyadicMaxIncrement (s t : Icc a b) (hst : s ≤ t)
    (ω : H × VectorPath a b ι) :
    Tendsto (fun n => reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω) atTop (𝓝 0) :=
  tendsto_dyadicPathMaxIncrement s t hst _

theorem measurable_reverseDyadicMaxIncrement (hx : Measurable x) (s t : Icc a b)
    (hst : s ≤ t) (n : ℕ) :
    Measurable (reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n) :=
  (continuous_dyadicPathMaxIncrement s t hst n).measurable.comp
    (measurable_reverseHistoryPath prior hD hm heta hab hx)

theorem measurableSet_reverseDyadicMaxIncrement (hx : Measurable x) (s t : Icc a b)
    (hst : s ≤ t) (n : ℕ) (δ : ℝ) :
    MeasurableSet {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω} :=
  measurableSet_lt measurable_const (measurable_reverseDyadicMaxIncrement prior hD hm heta hab x hx s t hst n)

/-- The actual bad-event mass tends to zero even for an unnormalized finite label law. -/
theorem tendsto_measure_reverseDyadicMaxIncrement (μ : Measure H) [IsFiniteMeasure μ]
    (hx : Measurable x) (s t : Icc a b) (hst : s ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (μ.prod (vectorPathLaw hab ι))
      {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}) atTop (𝓝 0) := by
  have hp := measurable_reverseHistoryPath prior hD hm heta hab hx
  have he (n : ℕ) : ((μ.prod (vectorPathLaw hab ι)).map (reverseHistoryPath prior hD hm heta hab x))
      {w | δ < dyadicPathMaxIncrement s t hst n w} =
      (μ.prod (vectorPathLaw hab ι)) {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω} := by
    rw [Measure.map_apply hp (isOpen_lt continuous_const (continuous_dyadicPathMaxIncrement s t hst n)).measurableSet]
    rfl
  have ht := tendsto_measure_dyadicPathMaxIncrement
    ((μ.prod (vectorPathLaw hab ι)).map (reverseHistoryPath prior hD hm heta hab x)) s t hst hδ
  simpa only [he] using ht

/-- The real finite bad-event mass also tends to zero, without a toReal infinity convention. -/
theorem tendsto_measureReal_reverseDyadicMaxIncrement (μ : Measure H) [IsFiniteMeasure μ]
    (hx : Measurable x) (s t : Icc a b) (hst : s ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (μ.prod (vectorPathLaw hab ι)).real
      {ω | δ < reverseDyadicMaxIncrement prior hD hm heta hab x s t hst n ω}) atTop (𝓝 0) := by
  have ht := tendsto_measure_reverseDyadicMaxIncrement prior hD hm heta hab x μ hx s t hst hδ
  simpa only [measureReal_def] using
    (ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top _ _)).mpr ht

end SqrtDiffusion.Diffusion
