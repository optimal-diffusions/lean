import SqrtDiffusion.Probability.HellingerRestriction
import SqrtDiffusion.Probability.TotalVariation

/-!
# Analytic stopping comparison

A stopped-history construction must establish agreement on the no-stop
restriction. These theorems then recover original-history Hellinger, event
transfer, and terminal total-variation bounds with the source constants.
-/

open MeasureTheory

namespace SqrtDiffusion

open Probability

variable {Ω : Type*} [MeasurableSpace Ω]

theorem totalVariationDistance_le_compl_of_restrict_eq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (s : Set Ω) (hs : MeasurableSet s) (hPQ : P.restrict s = Q.restrict s) :
    totalVariationDistance P Q ≤ P.real sᶜ := by
  apply totalVariationDistance_le_of_forall
  intro A _hA
  have hP := measureReal_le_add_compl_of_restrict_eq P Q s hs hPQ A
  have hQ := measureReal_le_add_compl_of_restrict_eq Q P s hs hPQ.symm A
  rw [← measureReal_compl_eq_of_restrict_eq P Q s hs hPQ] at hQ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem totalVariationDistance_le_of_restrict_eq (P Q P' Q' : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (s : Set Ω) (hs : MeasurableSet s)
    (hP : P.restrict s = P'.restrict s) (hQ : Q.restrict s = Q'.restrict s) :
    totalVariationDistance P Q ≤
      3 * P.real sᶜ + Real.sqrt (squaredHellinger P' Q') + 2 * squaredHellinger P' Q' := by
  have htri1 := totalVariationDistance_triangle P P' Q
  have htri2 := totalVariationDistance_triangle P' Q' Q
  have hPP := totalVariationDistance_le_compl_of_restrict_eq P P' s hs hP
  have hQQ := totalVariationDistance_le_compl_of_restrict_eq Q Q' s hs hQ
  rw [totalVariationDistance_comm Q Q'] at hQQ
  have hPQ := totalVariationDistance_le_sqrt_squaredHellinger P' Q'
  have hstop := measureReal_le_two_mul_add_two_mul_squaredHellinger P' Q' sᶜ
  rw [← measureReal_compl_eq_of_restrict_eq P P' s hs hP,
    ← measureReal_compl_eq_of_restrict_eq Q Q' s hs hQ] at hstop
  linarith

/-- Quantitative terminal-law bound, after no-stop full-history agreement has been proved. -/
theorem totalVariationDistance_map_le_of_restrict_eq {β : Type*} [MeasurableSpace β]
    (P Q P' Q' : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    (s : Set Ω) (hs : MeasurableSet s)
    (hP : P.restrict s = P'.restrict s) (hQ : Q.restrict s = Q'.restrict s)
    (f : Ω → β) (hf : Measurable f) (ε₁ ε₂ : ℝ)
    (hstop : P.real sᶜ ≤ ε₁) (hH : squaredHellinger P' Q' ≤ ε₂) :
    totalVariationDistance (P.map f) (Q.map f) ≤ 3 * ε₁ + Real.sqrt ε₂ + 2 * ε₂ := by
  have h := (totalVariationDistance_map_le P Q f hf).trans
    (totalVariationDistance_le_of_restrict_eq P Q P' Q' s hs hP hQ)
  have hsqrt := Real.sqrt_le_sqrt hH
  linarith

end SqrtDiffusion
