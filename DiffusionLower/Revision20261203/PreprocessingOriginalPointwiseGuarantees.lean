import DiffusionLower.Revision20261203.PreprocessingProductFamilyAverage
import DiffusionLower.Revision20261203.PreprocessingUnitDilationGuarantees

/-! Literal A.17 guarantees are needed only for pointwise-accurate
inputs, rather than for the larger marginal-score class of (3.15). -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3500000

def originalPointwiseAccuracy {d : ℕ} (δ esc : ℝ) (P : Measure (Euc d)) (s : Field d) : Prop :=
  ∀ t≥δ, ∀ x, sqrt t * ‖s t x-exactScore P t x‖≤esc

variable {d m p N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

structure OriginalPointwiseGuarantees (C : ℝ)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (α : ℝ) (P q : ℝ≥0∞) : Prop where
  offline_bound : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc C →
    originalPointwiseAccuracy δ esc I.prior I.field →
    (∫⁻ p, A.queryCount I.positiveOracle p ∂originalTrainingLaw kind δ I.prior offline)≤P
  fresh_bound : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc C →
    originalPointwiseAccuracy δ esc I.prior I.field →
    (∫⁻ p, originalFreshCost A F I.positiveOracle p ∂(originalTrainingLaw kind δ I.prior offline).prod fresh)≤q
  loss_bound : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc C →
    originalPointwiseAccuracy δ esc I.prior I.field →
    (∫ p, ambientConditionalLoss false A F fresh I p ∂originalTrainingLaw kind δ I.prior offline)≤α

theorem OriginalUniformGuarantees.toPointwise {C α : ℝ}
    {A : OriginalPrep d N Ω S} {F : OriginalFresh d N S Λ} {kind : TrainingKind}
    {offline : Measure Ω} {fresh : Measure Λ} [IsProbabilityMeasure fresh] {P q : ℝ≥0∞}
    (H : OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh false α P q) :
    OriginalPointwiseGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh α P q :=
  ⟨fun _ h _ => H.offline_bound _ h,fun _ h _ => H.fresh_bound _ h,fun _ h _ => H.loss_bound _ h⟩

theorem originalPadUnitInput_pointwise (hm : 0<m) (I : OriginalPaddableUnitInput m (m+p) esc)
    (hI : originalPointwiseAccuracy 1 esc I.prior I.field) :
    originalPointwiseAccuracy 1 esc (originalPadUnitInput hm I).prior (originalPadUnitInput hm I).field := by
  intro t ht x
  let h := originalPadDim m p
  have ht0 : (0:ℝ)<t := zero_lt_one.trans_le ht
  change sqrt t * ‖Dense.embeddedField h 1 I.field t x -
    exactScore (Dense.embeddedPrior h 1 I.prior) t x‖≤esc
  rw [Dense.exactScore_embeddedPrior h zero_lt_one ht0 I.prior I.memLp]
  simp only [Dense.embeddedField,ite_eq_left ht0,Dense.localVariance,Dense.localPoint,one_pow,
    div_one,inv_one,one_smul,sub_sub_sub_cancel_right,← map_sub,Dense.norm_padding]
  exact hI t ht (Dense.projection h x)

theorem unitDilationInput_pointwise (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (I : Input d d 1 esc) (hI : originalPointwiseAccuracy 1 esc I.prior I.field) :
    originalPointwiseAccuracy δ esc (unitDilationInput hd hδ hδ1 I).prior
      (unitDilationInput hd hδ hδ1 I).field := by
  intro t ht x
  have ht0 : 0<t := hδ.trans_le ht
  have hs : 0<sqrt δ := sqrt_pos.2 hδ
  have hτ : 1≤t/δ := (le_div_iff₀ hδ).2 (by simpa using ht)
  change sqrt t * ‖Cloud.dilateField (sqrt δ) I.field t x -
    exactScore (Cloud.dilate (sqrt δ) I.prior) t x‖≤esc
  rw [Cloud.exactScore_dilate hs ht0]
  unfold Cloud.dilateField
  rw [sq_sqrt hδ.le,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hs),← mul_assoc,
    ← div_eq_mul_inv,← Real.sqrt_div ht0.le]
  exact hI (t/δ) hτ ((sqrt δ)⁻¹ • x)

end
end DiffusionLower.Revision20261203
