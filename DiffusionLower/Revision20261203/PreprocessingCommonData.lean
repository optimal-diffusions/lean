import DiffusionLower.Revision20261203.PreprocessingConditionalScoreTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Conditional risk of the common-score pair in the very small
tolerance portion of Remark 3.8. This integrates true conditional risk
only after coupling the complete stored-data experiment. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1500000

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

theorem joint_matching_data_expected_risk
    (κ : Measure (S × T)) [IsProbabilityMeasure κ]
    (P : Measure S) (Q : Measure T)
    (hP : κ.map Prod.fst=P) (hQ : κ.map Prod.snd=Q)
    (E : Set (S × T)) (hE : MeasurableSet E)
    (u : S → ℝ) (v : T → ℝ)
    (hu : Integrable u P) (hv : Integrable v Q)
    (hu0 : ∀ x, 0≤u x) (hv0 : ∀ y, 0≤v y) {Δ : ℝ}
    (hmatch : ∀ p∈E, Δ≤u p.1+v p.2) :
    Δ*κ.real E ≤ (∫ x, u x ∂P)+(∫ y, v y ∂Q) := by
  have hu' : Integrable (fun p : S × T => u p.1) κ := by
    have H : Integrable u (κ.map Prod.fst) := by rw [hP]; exact hu
    exact (integrable_map_measure H.aestronglyMeasurable measurable_fst.aemeasurable).1 H
  have hv' : Integrable (fun p : S × T => v p.2) κ := by
    have H : Integrable v (κ.map Prod.snd) := by rw [hQ]; exact hv
    exact (integrable_map_measure H.aestronglyMeasurable measurable_snd.aemeasurable).1 H
  have H : (∫ p, E.indicator (fun _ => Δ) p ∂κ)≤
      ∫ p : S × T, u p.1+v p.2 ∂κ := by
    apply integral_mono ((integrable_const Δ).indicator hE) (hu'.add hv')
    intro p
    by_cases h : p∈E
    · rw [indicator_of_mem h]
      exact hmatch p h
    · rw [indicator_of_notMem h]
      exact add_nonneg (hu0 p.1) (hv0 p.2)
  rw [integral_indicator hE,integral_const,integral_add hu' hv',
    ← integral_map measurable_fst.aemeasurable (hP ▸ hu.aestronglyMeasurable),
    ← integral_map measurable_snd.aemeasurable (hQ ▸ hv.aestronglyMeasurable),hP,hQ,
    measureReal_restrict_apply_univ,smul_eq_mul,mul_comm (κ.real E)] at H
  exact H

theorem common_score_small_data_incompatible_risk
    (κ : Measure (S × T)) [IsProbabilityMeasure κ] (P : Measure S) (Q : Measure T)
    (hP : κ.map Prod.fst=P) (hQ : κ.map Prod.snd=Q)
    (E : Set (S × T)) (hE : MeasurableSet E)
    (u : S → ℝ) (v : T → ℝ) (hu : Integrable u P) (hv : Integrable v Q)
    (hu0 : ∀ x, 0≤u x) (hv0 : ∀ y, 0≤v y)
    {α Δ : ℝ} (hα : 0≤α) (hsep : 4*α<Δ) (hC : 1/2≤κ.real E)
    (hmatch : ∀ p∈E, Δ≤u p.1+v p.2)
    (hU : (∫ x, u x ∂P)≤α) (hV : (∫ y, v y ∂Q)≤α) : False := by
  have hLow := joint_matching_data_expected_risk κ P Q hP hQ E hE u v hu hv hu0 hv0 hmatch
  have hΔ : 0≤Δ := by linarith
  have hBound := mul_le_mul_of_nonneg_left hC hΔ
  linarith

end
end DiffusionLower.Revision20261203
