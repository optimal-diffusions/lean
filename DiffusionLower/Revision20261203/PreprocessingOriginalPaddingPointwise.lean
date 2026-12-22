import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingInput

/-! A normalized pointwise promise implies the actual marginal score
condition on an unbounded active block. The moment allowance is still
the ambient dimension supplied by the caller. -/
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 780000

variable {m d : ℕ} {esc : ℝ}

def OriginalPaddableUnitInput.ofPointwise (P : Measure (Euc m)) [IsProbabilityMeasure P]
    (s : Field m) (hM : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂P)≤(d:ℝ≥0∞))
    (hS : Measurable s.onQueries) (he : 0≤esc)
    (hPoint : ∀ t≥1, ∀ x, sqrt t * ‖s t x-exactScore P t x‖≤esc) :
    OriginalPaddableUnitInput m d esc := by
  refine ⟨P,s,inferInstance,hM,⟨hS,fun t ht => ?_⟩⟩
  let _ := isProbabilityMeasure_smoothed P t
  have hT : 0<t := zero_lt_one.trans_le ht
  have hSq (x : Euc m) : ‖s t x-exactScore P t x‖^2≤esc^2/t := by
    have H := (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)) he).2 (hPoint t ht x)
    rw [mul_pow,sq_sqrt hT.le] at H
    exact (le_div_iff₀ hT).2 (by simpa only [mul_comm] using H)
  calc
    _ ≤ ENNReal.ofReal t*(∫⁻ _ : Euc m, ENNReal.ofReal (esc^2/t) ∂smoothed P t) :=
      mul_le_mul' le_rfl (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hSq x)))
    _ = ENNReal.ofReal (esc^2) := by
      rw [lintegral_const,measure_univ,mul_one,← ENNReal.ofReal_mul hT.le]
      congr 1
      field_simp [hT.ne']

theorem OriginalPaddableUnitInput.ofPointwise_fields (P : Measure (Euc m)) [IsProbabilityMeasure P]
    (s : Field m) (hM : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂P)≤(d:ℝ≥0∞))
    (hS : Measurable s.onQueries) (he : 0≤esc)
    (hPoint : ∀ t≥1, ∀ x, sqrt t * ‖s t x-exactScore P t x‖≤esc) :
    (OriginalPaddableUnitInput.ofPointwise P s hM hS he hPoint).prior=P ∧
      (OriginalPaddableUnitInput.ofPointwise P s hM hS he hPoint).field=s := ⟨rfl,rfl⟩

end
end DiffusionLower.Revision20261203
