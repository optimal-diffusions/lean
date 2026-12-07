import DiffusionLower.Cloud.RevisedReference
import DiffusionLower.Cloud.Dilation
import DiffusionLower.Model.PositiveQueries

/-!
# Revised ambient dilation at physical variance delta

Lemma 2.5 maps the radius-sqrt(d) prior and actual positive-variance score
at raw variance one back to the original ambient source. The risk identity
does not restrict the available queries below delta.
-/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.Cloud.Revised
noncomputable section

variable {d : ℕ} {δ esc : ℝ}

/-- The ambient prior preserves the returned covariance/Euclidean dimension:
only its coordinates are scaled by sqrt(delta). -/
theorem admissiblePrior_dilation (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ Real.sqrt d) :
    IsAdmissiblePrior d (d:ℝ) δ (Cloud.dilate (Real.sqrt δ) ν) := by
  have hm : Measurable (fun y : Euc d => Real.sqrt δ • y) := by fun_prop
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · unfold Cloud.dilate
    rw [lintegral_map (by fun_prop) hm]
    have hsq : ∀ᵐ y ∂ν, ‖Real.sqrt δ • y‖^2 ≤ (d:ℝ) := by
      filter_upwards [hν] with y hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hδ.le]
      have hy2 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hy
      rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ d)] at hy2
      exact (mul_le_mul_of_nonneg_left hy2 hδ.le).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ1 (by positivity : (0:ℝ) ≤ d))
    calc
      _ ≤ ∫⁻ _ : Euc d, ENNReal.ofReal (d:ℝ) ∂ν :=
        lintegral_mono_ae (hsq.mono fun y hy => ENNReal.ofReal_le_ofReal hy)
      _ = _ := by simp
  · exact SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd _ _

theorem measurable_dilateField (_hδ : 0 < δ) (s : Field d) (hs : Measurable s.onQueries) :
    Measurable (Field.onQueries (Cloud.dilateField (Real.sqrt δ) s)) := by
  have hmap : Measurable (fun p : Query d =>
      (p.1/(Real.sqrt δ)^2, (Real.sqrt δ)⁻¹ • p.2)) := by fun_prop
  have hc : Measurable (fun _ : Query d => (Real.sqrt δ)⁻¹) := measurable_const
  exact hc.smul (hs.comp hmap)

theorem admissibleField_dilation (hδ : 0 < δ) (ν : Measure (Euc d)) [SFinite ν]
    (s : Field d) (hs : Measurable s.onQueries)
    (hRisk : ∀ t : ℝ, 1 ≤ t → ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖s t x-exactScore ν t x‖^2) ∂smoothed ν t) ≤
      ENNReal.ofReal (esc^2)) :
    IsAdmissibleField d δ esc (Cloud.dilate (Real.sqrt δ) ν) (Cloud.dilateField (Real.sqrt δ) s) := by
  refine ⟨measurable_dilateField hδ s hs, ?_⟩
  intro t ht
  have htp : 0 < t := hδ.trans_le ht
  have hscale : 1 ≤ t/δ := (le_div_iff₀ hδ).2 (by simpa only [one_mul] using ht)
  rw [Cloud.scoreError_dilate (Real.sqrt_pos.2 hδ) htp, Real.sq_sqrt hδ.le,
    ← mul_assoc, ← ENNReal.ofReal_mul htp.le]
  simpa only [div_eq_mul_inv] using hRisk (t/δ) hscale

theorem normalized_lintegral_error_eq (ν : Measure (Euc d)) (s : Field d)
    {t : ℝ} (ht : 0 ≤ t)
    (hi : Integrable (fun x => ‖s t x - exactScore ν t x‖^2) (smoothed ν t)) :
    ENNReal.ofReal t *
      (∫⁻ x, ENNReal.ofReal (‖s t x - exactScore ν t x‖^2) ∂smoothed ν t) =
        ENNReal.ofReal (t * ∫ x, ‖s t x - exactScore ν t x‖^2 ∂smoothed ν t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun x => sq_nonneg _)), ENNReal.ofReal_mul ht]

end
end DiffusionLower.Cloud.Revised
