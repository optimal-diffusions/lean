import DiffusionLower.CurrentManuscript.PreprocessingPointwiseGuarantees
import SqrtDiffusion.CurrentMatching.ExactOriginalPhysical

/-! The exact-score preprocessing floor applies to the current pointwise paired class. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SqrtDiffusion.CurrentMatching.ExactModel

theorem exactBothClass_subset_currentPointwise {d : ℕ} {D δ esc C : ℝ} (he : 0≤esc) :
    exactBothClass d D δ esc C ⊆ allTimePointwiseBothScoresClass d D δ esc C := by
  intro I hI
  refine ⟨?_,exactBothClass_subset_allTimeBoth d D δ esc C hI⟩
  intro t ht x
  simp only [hI.1 t ht x,sub_self,norm_zero,mul_zero]
  exact he

theorem current_pointwise_exact_floor :
    ∃ cpre : ℝ, 0<cpre ∧ ∃ d₀ : ℕ, ∀ {d N : ℕ}, d₀≤d → (N:ℝ)≤exp (cpre*d) →
      ∀ {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]
      (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
      (off : Measure Ω) [IsProbabilityMeasure off] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
      {esc C risk : ℝ} {q : ℝ≥0∞}, 0≤esc → 1≤C → risk≤49/100 →
      CurrentPointwiseGuarantees d N esc C A F .clean off fresh risk q →
      ENNReal.ofReal ((1:ℝ)/8)≤q := by
  obtain ⟨cpre,hcpre,d₀,h⟩ := exists_original_physical_floor
  refine ⟨cpre,hcpre,d₀,?_⟩
  intro d N hd hN Ω Λ S _ _ _ A F off _ fresh _ esc C risk q he hC hrisk HG
  exact h hd hN A F off fresh zero_lt_one le_rfl hC hrisk HG.offline_exact false
    (allTimePointwiseBothScoresClass d d 1 esc C) q (exactBothClass_subset_currentPointwise he)
    HG.fresh_bound HG.loss_bound

end DiffusionLower.CurrentManuscript
