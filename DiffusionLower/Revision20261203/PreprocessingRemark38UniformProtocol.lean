import DiffusionLower.Revision20261203.PreprocessingExactFloorUniversal
import DiffusionLower.Revision20261203.PreprocessingRemark38TinyJoin
import DiffusionLower.Revision20261203.PreprocessingLabeledAsymptoticCalibration

/-! Common notation for the actual inputwise fresh-draw guarantees.
The uniform quantifier ranges over the revised simultaneous score class,
not the proof's latent book law. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

structure OriginalUniformGuarantees (C : ℝ)
    (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (useH : Bool) (α : ℝ) (P q : ℝ≥0∞) : Prop where
  offline_bound : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc C →
    (∫⁻ p, A.queryCount I.positiveOracle p ∂originalTrainingLaw kind δ I.prior offline)≤P
  fresh_bound : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc C →
    (∫⁻ p, originalFreshCost A F I.positiveOracle p ∂(originalTrainingLaw kind δ I.prior offline).prod fresh)≤q
  loss_bound : ∀ I : Input d d δ esc, I∈revisedBothScoresClass d d δ esc C →
    (∫ p, ambientConditionalLoss useH A F fresh I p ∂originalTrainingLaw kind δ I.prior offline)≤α

theorem revisedBothScoresClass_mono {C C' : ℝ} (hδ : 0<δ) (hC : C≤C') :
    revisedBothScoresClass d d δ esc C ⊆ revisedBothScoresClass d d δ esc C' := by
  have hM : C*d/δ≤C'*d/δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg d)) hδ.le
  rintro I ⟨⟨hS,hL⟩,hE⟩
  exact ⟨⟨hS,fun t ht x y => (hL t ht x y).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))⟩,fun t ht x y => (hE t ht x y).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))⟩

theorem OriginalUniformGuarantees.restrict {C C' : ℝ}
    {A : OriginalPrep d N Ω S} {F : OriginalFresh d N S Λ} {kind : TrainingKind}
    {offline : Measure Ω} {fresh : Measure Λ} [IsProbabilityMeasure fresh]
    {useH : Bool} {α : ℝ} {P q : ℝ≥0∞} (hδ : 0<δ) (h : C≤C')
    (H : OriginalUniformGuarantees (δ:=δ) (esc:=esc) C' A F kind offline fresh useH α P q) :
    OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh useH α P q :=
  ⟨fun I hI => H.offline_bound I (revisedBothScoresClass_mono hδ h hI),
   fun I hI => H.fresh_bound I (revisedBothScoresClass_mono hδ h hI),
   fun I hI => H.loss_bound I (revisedBothScoresClass_mono hδ h hI)⟩

def remark38Tolerance (useH : Bool) (α : ℝ) : ℝ := if useH then α^2 else α

theorem remark38Tolerance_pos (useH : Bool) {α : ℝ} (h : 0<α) :
    0<remark38Tolerance useH α := by cases useH <;> unfold remark38Tolerance <;> simp <;> positivity

theorem remark38Tolerance_le (useH : Bool) {α : ℝ} (h : 0<α) (h1 : α≤1) :
    remark38Tolerance useH α≤α := by
  cases useH
  · exact le_rfl
  · change α^2≤α
    nlinarith only [mul_le_mul_of_nonneg_right h1 h.le]

theorem remark38Tolerance_recovers (useH : Bool) {α : ℝ} (h : 0<α) :
    (if useH then sqrt (remark38Tolerance useH α) else remark38Tolerance useH α)=α := by
  cases useH
  · rfl
  · exact sqrt_sq h.le

theorem remark38_count_budget_N {c : ℝ} {P : ℝ≥0∞}
    (h : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (c*(d:ℝ)))) : (N:ℝ)≤exp (c*(d:ℝ)) := by
  rw [← ENNReal.ofReal_natCast] at h
  exact (ENNReal.ofReal_le_ofReal_iff (exp_nonneg _)).1 (le_self_add.trans h)

theorem remark38_count_budget_mono {c c' : ℝ} {P : ℝ≥0∞} (hc : c≤c')
    (h : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (c*(d:ℝ)))) :
    (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (c'*(d:ℝ))) :=
  h.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))))

theorem remark38_scaled_rate_max {q : ℝ≥0∞} {d u esc a : ℝ} (ha : 0≤a)
    (h0 : ENNReal.ofReal a≤q)
    (hM : ENNReal.ofReal (a*remark38Middle d esc)≤q)
    (hB : ENNReal.ofReal (a*remark38Bulk d esc u)≤q) :
    ENNReal.ofReal (a*remark38Rate d esc u)≤q := by
  unfold remark38Rate
  rw [mul_max_of_nonneg _ _ ha,mul_max_of_nonneg _ _ ha,mul_one,ENNReal.ofReal_max,ENNReal.ofReal_max]
  exact max_le h0 (max_le hM hB)

end
end DiffusionLower.Revision20261203
