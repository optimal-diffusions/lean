import SqrtDiffusion.Predictor.NovemberCausalFirstFailure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Map

/-! The oracle-error threshold under an unnormalized preceding-success gate.
The Gaussian query domination is an input to this measure-theoretic wrapper. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- A discarded mass plus a dominated *kept* query law gives the literal
first-bad score threshold bound. Neither the earlier successes nor the
current Gaussian retention event is used to renormalize the law. -/
theorem score_threshold_of_retained_query
    (μ : Measure Ω) (reference : Measure Y)
    (pre keep : Set Ω) (query : Ω → Y) (loss : Y → ℝ≥0∞)
    (hq : Measurable query) (hl : Measurable loss)
    {D δ ζ a : ℝ≥0∞} (ha : a ≠ 0) (ha' : a ≠ ∞)
    (hDom : (μ.restrict (pre ∩ keep)).map query ≤ D • reference)
    (hDiscard : μ (pre ∩ keepᶜ) ≤ δ)
    (hLoss : (∫⁻ y, loss y ∂reference) ≤ ζ) :
    μ (pre ∩ {x | a ≤ loss (query x)}) ≤ δ + D*(ζ/a) := by
  let S := {y | a ≤ loss y}
  have hS : MeasurableSet S := measurableSet_le measurable_const hl
  have hmark : reference S ≤ ζ/a :=
    (meas_ge_le_lintegral_div (μ := reference) hl.aemeasurable ha ha').trans
      (ENNReal.div_le_div_right hLoss a)
  have hkeep : μ (query ⁻¹' S ∩ (pre ∩ keep)) ≤ D*(ζ/a) := by
    have hh := Measure.le_iff.mp hDom S hS
    rw [Measure.map_apply hq hS, Measure.restrict_apply (hq hS), Measure.smul_apply] at hh
    exact hh.trans (mul_le_mul' le_rfl hmark)
  have hsubset : (pre ∩ {x | a ≤ loss (query x)}) ⊆
      (pre ∩ keepᶜ) ∪ (query ⁻¹' S ∩ (pre ∩ keep)) := by
    rintro x ⟨hp,hx⟩
    by_cases hk : x ∈ keep
    · exact Or.inr ⟨hx,hp,hk⟩
    · exact Or.inl ⟨hp,hk⟩
  exact (measure_mono hsubset).trans ((measure_union_le _ _).trans (add_le_add hDiscard hkeep))

end SqrtDiffusion.Predictor.NovemberCausal
