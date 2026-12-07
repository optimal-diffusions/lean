import SqrtDiffusion.Probability.HellingerLikelihood

/-! Invariance under lossless measurable changes of history coordinates. -/

open MeasureTheory

namespace SqrtDiffusion

open Probability

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem squaredHellinger_map (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → β} (hf : MeasurableEmbedding f) :
    squaredHellinger (P.map f) (Q.map f) = squaredHellinger P Q := by
  unfold squaredHellinger
  rw [← Measure.map_add P Q hf.measurable]
  rw [hf.integral_map]
  apply integral_congr_ae
  filter_upwards [hf.rnDeriv_map P (P + Q), hf.rnDeriv_map Q (P + Q)] with x hxP hxQ
  simp only [sqrtDensity, hxP, hxQ]

theorem integral_triangularDiscrim_rnDeriv_map (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → β} (hf : MeasurableEmbedding f) :
    (∫ b, triangularDiscrim (((Q.map f).rnDeriv (P.map f) b).toReal) ∂(P.map f)) =
      ∫ a, triangularDiscrim ((Q.rnDeriv P a).toReal) ∂P := by
  rw [hf.integral_map]
  apply integral_congr_ae
  filter_upwards [hf.rnDeriv_map Q P] with a ha
  simp only [ha]

end SqrtDiffusion
