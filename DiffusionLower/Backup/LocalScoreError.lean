import DiffusionLower.Backup.ApproximateScoreValue
import DiffusionLower.Model.Class

/-!
# Actual reverse conditional score error

L2 of the independently reviewed local-majorant contract, released by the
coordinator on 2026-10-17. The error stays extended until its finiteness is
proved from the original normalized score promise and actual disintegration.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

def reverseScoreError (π : Measure (Euc d)) (f : Query d → Euc d)
    (t delta : ℝ) (y : Euc d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖physicalScoreError π f t x‖^2) ∂reverseKernel π t delta y

theorem measurable_reverseScoreError (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    Measurable (reverseScoreError π f t delta) := by
  let := reverseKernel_isMarkov π ht hd
  exact (((measurable_physicalScoreError π hπ hf ht).norm.pow_const 2).ennreal_ofReal.comp
    (measurable_snd : Measurable (Prod.snd : Euc d × Euc d → Euc d))).lintegral_kernel_prod_right'

theorem lintegral_reverseScoreError (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) :
    (∫⁻ y, reverseScoreError π f t delta y ∂smoothed π (t+delta)) =
      ∫⁻ x, ENNReal.ofReal (‖physicalScoreError π f t x‖^2) ∂smoothed π t := by
  let := reverseKernel_isMarkov π ht hd
  let := isProbabilityMeasure_smoothed π t
  let := isProbabilityMeasure_smoothed π (t+delta)
  have hm := ((measurable_physicalScoreError π hπ hf ht).norm.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ p, ENNReal.ofReal (‖physicalScoreError π f t p.2‖^2)
        ∂(smoothed π (t+delta) ⊗ₘ reverseKernel π t delta) :=
      (Measure.lintegral_compProd (hm.comp measurable_snd)).symm
    _ = ∫⁻ p, ENNReal.ofReal (‖physicalScoreError π f t p.1‖^2) ∂forwardPairLaw π t delta := by
      rw [reverseKernel_disintegration π ht hd,lintegral_map (f := fun p : Euc d × Euc d => ENNReal.ofReal (‖physicalScoreError π f t p.2‖^2)) (hm.comp measurable_snd) measurable_swap]
      rfl
    _ = _ := by
      rw [forwardPairLaw_eq,lintegral_map (f := fun p : Euc d × Euc d => ENNReal.ofReal (‖physicalScoreError π f t p.1‖^2)) (hm.comp measurable_fst) (by fun_prop)]
      change (∫⁻ p : Euc d × Euc d, ENNReal.ofReal (‖physicalScoreError π f t p.1‖^2)
        ∂(smoothed π t).prod (stdGaussian (Euc d))) = _
      rw [lintegral_prod (fun p : Euc d × Euc d => ENNReal.ofReal (‖physicalScoreError π f t p.1‖^2)) (hm.comp measurable_fst).aemeasurable]
      simp

theorem physicalScoreError_lintegral_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {field : Field d} {delta0 esc t : ℝ} (hf : IsAdmissibleField d delta0 esc π field)
    (ht : 0 < t) (hs : delta0 ≤ t) :
    (∫⁻ x, ENNReal.ofReal (‖physicalScoreError π field.onQueries t x‖^2) ∂smoothed π t) ≤
      ENNReal.ofReal (esc^2/t) := by
  have hpos := ENNReal.ofReal_pos.mpr ht
  have h := mul_le_mul' (le_refl ((ENNReal.ofReal t)⁻¹)) (hf.score_error t hs)
  rw [← mul_assoc,ENNReal.inv_mul_cancel hpos.ne' ENNReal.ofReal_ne_top,one_mul] at h
  change (∫⁻ x, ENNReal.ofReal (‖physicalScoreError π field.onQueries t x‖^2) ∂smoothed π t) ≤ _ at h
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos ht,← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
  congr 1
  ring

theorem reverseScoreError_finite_ae (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {field : Field d} {delta0 esc t delta : ℝ}
    (hf : IsAdmissibleField d delta0 esc π field) (ht : 0 < t) (hd : 0 < delta)
    (hs : delta0 ≤ t) :
    ∀ᵐ y ∂smoothed π (t+delta), reverseScoreError π field.onQueries t delta y ≠ ∞ := by
  have htotal : (∫⁻ y, reverseScoreError π field.onQueries t delta y ∂smoothed π (t+delta)) ≠ ∞ := by
    rw [lintegral_reverseScoreError π hπ (f := field.onQueries) hf.measurable ht hd]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (physicalScoreError_lintegral_le π hf ht hs)
  exact (ae_lt_top (measurable_reverseScoreError π hπ hf.measurable ht hd) htotal).mono fun _ h => h.ne

theorem reverseScoreError_integrable (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (y : Euc d) (hfinite : reverseScoreError π f t delta y ≠ ∞) :
    Integrable (fun x => ‖physicalScoreError π f t x‖^2) (reverseKernel π t delta y) := by
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_physicalScoreError π hπ hf ht).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mp hfinite

theorem reverseScoreError_eq_ofReal_integral (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (y : Euc d) (hfinite : reverseScoreError π f t delta y ≠ ∞) :
    reverseScoreError π f t delta y =
      ENNReal.ofReal (∫ x, ‖physicalScoreError π f t x‖^2 ∂reverseKernel π t delta y) :=
  (ofReal_integral_eq_lintegral_ofReal (reverseScoreError_integrable π hπ hf ht y hfinite)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm

end DiffusionLower.Backup
