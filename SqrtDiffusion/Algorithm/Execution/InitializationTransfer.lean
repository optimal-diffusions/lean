import SqrtDiffusion.Probability.EntropyDistance
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-! # Thin initialization-budget consumers of existing entropy data processing -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.Probability
open scoped ENNReal
universe u v w
variable {α : Type u} {β : Type v} {Ω : Type w}
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- A common independent seed law preserves the input entropy exactly. -/
theorem initialization_klDiv_prod (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ρ : Measure β) [IsProbabilityMeasure ρ] :
    klDiv (P.prod ρ) (Q.prod ρ) = klDiv P Q := by
  simpa only [Measure.compProd_const] using klDiv_compProd_left P Q (Kernel.const α ρ)

/-- The measurable map will be instantiated with the actual complete run and raw trace. -/
theorem initialization_klDiv_prod_map_le (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ρ : Measure β) [IsProbabilityMeasure ρ]
    (f : α × β → Ω) (hf : Measurable f) :
    klDiv ((P.prod ρ).map f) ((Q.prod ρ).map f) ≤ klDiv P Q := by
  calc
    _ ≤ klDiv (P.prod ρ) (Q.prod ρ) := klDiv_map_le _ _ hf
    _ = _ := initialization_klDiv_prod P Q ρ

/-- Real-valued distance bounds keep the explicit finite KL proof. -/
theorem initialization_distance_bounds (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ε : ℝ) (hε : 0 ≤ ε)
    (hKL : klDiv P Q ≤ ENNReal.ofReal ε) :
    klDiv P Q ≠ ∞ ∧ squaredHellinger P Q ≤ ε ∧
      totalVariationDistance P Q ≤ Real.sqrt ε := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  refine ⟨hfin, ?_, totalVariationDistance_le_sqrt_of_klDiv_le P Q ε hε hKL⟩
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
  rw [ENNReal.toReal_ofReal hε] at hb
  exact (squaredHellinger_le_toReal_klDiv P Q hfin).trans hb

theorem initialization_event_transfer (P Q : Measure Ω) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ε : ℝ) (hε : 0 ≤ ε)
    (hKL : klDiv P Q ≤ ENNReal.ofReal ε) (A : Set Ω) (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ Real.sqrt ε :=
  (abs_measureReal_sub_le_totalVariationDistance P Q A hA).trans
    (totalVariationDistance_le_sqrt_of_klDiv_le P Q ε hε hKL)

end SqrtDiffusion.Algorithm.Execution
