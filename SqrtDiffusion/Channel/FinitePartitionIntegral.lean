import SqrtDiffusion.Channel.CoverPartition
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Channel
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
lemma measure_eq_sum_restrict_partition (μ : Measure Ω) (A : I → Set Ω)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hc : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i) : μ = ∑ i, μ.restrict (A i) := by
  classical
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hd hm, Measure.restrict_eq_self_of_ae_mem hc]
lemma lintegral_partition (μ : Measure Ω) (A : I → Set Ω)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hc : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i) (f : Ω → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑ i, ∫⁻ x in A i, f x ∂μ := by
  conv_lhs => rw [measure_eq_sum_restrict_partition μ A hm hd hc]
  exact lintegral_finsetSum_measure _ _ _
lemma lintegral_lintegral_partition (μ : Measure Ω) [SFinite μ] (A : I → Set Ω)
    (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hc : ∀ᵐ x ∂μ, x ∈ ⋃ i, A i) (f : Ω → Ω → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ x, ∫⁻ y, f x y ∂μ ∂μ) = ∑ i, ∑ j, ∫⁻ x in A i, ∫⁻ y in A j, f x y ∂μ ∂μ := by
  classical
  rw [lintegral_partition μ A hm hd hc]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [lintegral_partition μ A hm hd hc]
  rw [lintegral_finsetSum]
  intro j _
  exact hf.lintegral_prod_right'
end SqrtDiffusion.Channel
