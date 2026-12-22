import DiffusionLower.Revision20261203.LogUniformEvents
import DiffusionLower.Reduction.ConditionalHellinger
import SqrtDiffusion.Probability.TotalVariation

/-! Output-law obstructions which do not assume finite queries or any
oracle simulation. The hands-off choice of a common output may use the
entire shared field. -/

open MeasureTheory Set SqrtDiffusion

namespace DiffusionLower.Revision20261203

theorem hellinger_common_law_event {X : Type*} [MeasurableSpace X]
    (P Q M : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure M] {E : Set X} (hE : MeasurableSet E)
    {β h ε : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hp0 : 0 ≤ P.real E) (hQ : Q.real E ≤ 3*β) (hGap : h*β/3 ≤ Q.real E-P.real E)
    (hPout : squaredHellinger P M ≤ ε^2) (hQout : squaredHellinger Q M ≤ ε^2) :
    h^2*β ≤ 432*ε^2 := by
  have h1 := (DiffusionLower.ConditionalHellinger.event_root_gap_le P M hE).trans hPout
  have h2 := (DiffusionLower.ConditionalHellinger.event_root_gap_le Q M hE).trans hQout
  rw [← sq_abs] at h1 h2
  exact hellinger_common_output_from_event hβ hh hp0 hQ hGap
    ((sq_le_sq₀ (abs_nonneg _) hε).1 h1) ((sq_le_sq₀ (abs_nonneg _) hε).1 h2)

theorem tv_common_law_event {X : Type*} [MeasurableSpace X]
    (P Q M : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure M] {E : Set X} (hE : MeasurableSet E)
    {β h ε : ℝ} (hGap : h*β/3 ≤ Q.real E-P.real E)
    (hPout : totalVariationDistance P M ≤ ε) (hQout : totalVariationDistance Q M ≤ ε) :
    h*β ≤ 6*ε := by
  have h1 := (abs_measureReal_sub_le_totalVariationDistance P M E hE).trans hPout
  have h2 := (abs_measureReal_sub_le_totalVariationDistance Q M E hE).trans hQout
  exact tv_common_output_from_event hGap h1 h2

end DiffusionLower.Revision20261203
