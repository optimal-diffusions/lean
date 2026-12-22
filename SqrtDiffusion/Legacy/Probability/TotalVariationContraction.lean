import SqrtDiffusion.Probability.TotalVariationDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Total-variation contraction by Markov kernels

Bounded measurable tests taking values in [0,1] are controlled by TV. This
proves data processing on arbitrary measurable spaces without domination or
countable-generation hypotheses. The normalization is the probability
event-supremum distance, already identified with half the L¹ density distance.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion
open Probability
variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

theorem abs_integral_sub_le_totalVariationDistance (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    |(∫ x, f x ∂P) - ∫ x, f x ∂Q| ≤ totalVariationDistance P Q := by
  let ρ := P + Q
  have hP : P ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' P
  let u := fun x ↦ f x - 1 / 2
  have hu : Measurable u := hf.sub measurable_const
  have hub (x) : |u x| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [u]; linarith [h0 x],
    by dsimp [u]; linarith [h1 x]⟩
  have hfi (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x)
  let p := fun x ↦ (P.rnDeriv ρ x).toReal
  let q := fun x ↦ (Q.rnDeriv ρ x).toReal
  have hp : Integrable p ρ := integrable_toReal_rnDeriv ρ P
  have hq : Integrable q ρ := integrable_toReal_rnDeriv ρ Q
  have hip : Integrable (fun x ↦ p x * u x) ρ := hp.mul_bdd hu.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hub x)
  have hiq : Integrable (fun x ↦ q x * u x) ρ := hq.mul_bdd hu.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hub x)
  have hid : Integrable (fun x ↦ (p x - q x) * u x) ρ :=
    (hp.sub hq).mul_bdd hu.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hub x)
  have heq : (∫ x, f x ∂P) - ∫ x, f x ∂Q = ∫ x, (p x - q x) * u x ∂ρ := by
    calc
      _ = (∫ x, u x ∂P) - ∫ x, u x ∂Q := by
        simp [u, integral_sub (hfi _) (integrable_const _)]
      _ = (∫ x, p x * u x ∂ρ) - ∫ x, q x * u x ∂ρ := by
        rw [integral_toReal_rnDeriv_mul hP, integral_toReal_rnDeriv_mul hQ]
      _ = _ := by rw [← integral_sub hip hiq]; congr 1; ext x; ring
  rw [heq, totalVariationDistance_eq_integral_abs P Q ρ hP hQ]
  calc
    |∫ x, (p x - q x) * u x ∂ρ| ≤ ∫ x, |(p x - q x) * u x| ∂ρ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, |p x - q x| * (1 / 2) ∂ρ :=
      integral_mono hid.abs ((hp.sub hq).abs.mul_const _) (fun x ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hub x) (abs_nonneg _))
    _ = _ := by rw [integral_mul_const]; dsimp [p, q]; ring

theorem measureReal_comp (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Kernel Ω β) [IsMarkovKernel K] (s : Set β) (hs : MeasurableSet s) :
    (K ∘ₘ P).real s = ∫ x, (K x).real s ∂P := by
  rw [measureReal_def, Measure.bind_apply hs K.aemeasurable]
  exact (integral_toReal (K.measurable_coe hs).aemeasurable
    (Filter.Eventually.of_forall fun x ↦ measure_lt_top (K x) s)).symm

theorem totalVariationDistance_comp_le (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel Ω β) [IsMarkovKernel K] :
    totalVariationDistance (K ∘ₘ P) (K ∘ₘ Q) ≤ totalVariationDistance P Q := by
  apply totalVariationDistance_le_of_forall
  intro s hs
  rw [measureReal_comp P K s hs, measureReal_comp Q K s hs]
  exact abs_integral_sub_le_totalVariationDistance P Q (fun x ↦ (K x).real s)
    (K.measurable_coe hs).ennreal_toReal (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_le_one)
end SqrtDiffusion
