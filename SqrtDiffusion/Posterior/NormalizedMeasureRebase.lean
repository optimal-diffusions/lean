import SqrtDiffusion.Posterior.PositiveSecondMoment
import SqrtDiffusion.Posterior.HullInterpolation

/-! Exact normalized complex-weight transport across a genuine positive change of measure.
Algebraic identities are separated from genuine raw and vector integrability. -/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (r : Ω → ℝ) (hr : Measurable r) (hrnonneg : ∀ x, 0≤r x)
variable (W0 W1 : Ω → ℂ) (c : ℂ) (hc : c≠0)
variable (hraw : ∀ x, W0 x=c*((r x:ℂ)*W1 x))
include hr hrnonneg hraw

theorem partition_positiveWeight_rebase :
    partition μ W0 = c*partition (positiveWeightMeasure μ r) W1 := by
  rw [partition,partition,integral_positiveWeightMeasure_eq_weighted r W1 hr
    (Filter.Eventually.of_forall hrnonneg)]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Complex.real_smul] using hraw x

include hc in
theorem normalizedDensity_positiveWeight_rebase (x : Ω) :
    normalizedDensity μ W0 x = (r x:ℂ)*normalizedDensity (positiveWeightMeasure μ r) W1 x := by
  unfold normalizedDensity
  rw [partition_positiveWeight_rebase μ r hr hrnonneg W0 W1 c hraw,hraw]
  field_simp [hc]

include hc in
theorem integrable_positiveWeight_rebase (hW0 : Integrable W0 μ) :
    Integrable W1 (positiveWeightMeasure μ r) := by
  apply integrable_positiveWeightMeasure_of_weighted r W1 hr (Filter.Eventually.of_forall hrnonneg)
  apply (hW0.const_mul c⁻¹).congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [hraw]
    simp [Complex.real_smul,hc]

theorem partition_positiveWeight_rebase_ne_zero (hZ : partition μ W0≠0) :
    partition (positiveWeightMeasure μ r) W1≠0 := by
  intro hz
  apply hZ
  rw [partition_positiveWeight_rebase μ r hr hrnonneg W0 W1 c hraw,hz,mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
include hc

theorem normalized_integral_positiveWeight_rebase (V : Ω → E) :
    (∫ x, normalizedDensity μ W0 x • V x ∂μ) =
      ∫ x, normalizedDensity (positiveWeightMeasure μ r) W1 x • V x
        ∂positiveWeightMeasure μ r := by
  rw [integral_positiveWeightMeasure_eq_weighted r _ hr (Filter.Eventually.of_forall hrnonneg)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [normalizedDensity_positiveWeight_rebase μ r hr hrnonneg W0 W1 c hc hraw]
    change ((r x) • normalizedDensity (positiveWeightMeasure μ r) W1 x : ℂ) • V x = _
    exact smul_assoc _ _ _

omit [CompleteSpace E] in
theorem integrable_normalized_positiveWeight_rebase (V : Ω → E)
    (hV : Integrable (fun x => normalizedDensity μ W0 x • V x) μ) :
    Integrable (fun x => normalizedDensity (positiveWeightMeasure μ r) W1 x • V x)
      (positiveWeightMeasure μ r) := by
  apply integrable_positiveWeightMeasure_of_weighted r _ hr (Filter.Eventually.of_forall hrnonneg)
  apply hV.congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [normalizedDensity_positiveWeight_rebase μ r hr hrnonneg W0 W1 c hc hraw]
    change ((r x) • normalizedDensity (positiveWeightMeasure μ r) W1 x : ℂ) • V x = _
    exact smul_assoc _ _ _

end SqrtDiffusion.Posterior
