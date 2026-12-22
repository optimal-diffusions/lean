import DiffusionLower.Revision20261203.AmbientTerminal
import DiffusionLower.Revision20261203.CompactModelEnergy
import Mathlib.MeasureTheory.Group.Measure

/-! Apply the calibrated logistic-plus-Gaussian tail to the exact
observed ambient mixtures and project the original terminal model. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

namespace DiffusionLower.Revision20261203

theorem ambient_terminal_event_separation {δ β R b h : ℝ}
    (hδ : 0 < δ) (hβ0 : 0 < β) (hβ : β ≤ exp (-64)) (hβ1 : β ≤ 1/4)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hb : 0 ≤ b)
    (hR : 4*sqrt δ*log (1/β) < R)
    (hMass : b*log (R/(4*sqrt δ*log (1/β)))=β) :
    let s := sqrt δ/32
    let r := 4*sqrt δ*log (1/β)
    let K := ambientLogisticGaussian s δ
    let E := Ici (r/2)
    let P := ambientMixtureLaw K r R b β 0
    let Q := ambientMixtureLaw K r R b β h
    0 ≤ P.real E ∧ Q.real E ≤ 3*β ∧ h*β/3 ≤ Q.real E-P.real E := by
  let s := sqrt δ/32
  let r := 4*sqrt δ*log (1/β)
  let K := ambientLogisticGaussian s δ
  have hs : 0 < s := by unfold s; positivity
  have hl : 0 < log (1/β) := log_pos ((lt_div_iff₀ hβ0).2 (by linarith))
  have hr : 0 < r := by unfold r; positivity
  have hKC : Continuous K := continuous_iff_continuousAt.2
    (fun z => (ambient_logistic_gaussian_hasDerivAt hs hδ z).continuousAt)
  obtain ⟨hI,hM⟩ := ambient_logistic_gaussian_mass hs hδ
  have hKI (u : ℝ) : Integrable (fun z => K (z-u)) := by
    have H := measurePreserving_add_right (volume : Measure ℝ) (-u)
    have hI' : Integrable K ((volume : Measure ℝ).map (fun z => z+ -u)) := H.map_eq.symm ▸ hI
    change Integrable (K ∘ fun z : ℝ => z-u)
    simp_rw [sub_eq_add_neg]
    exact hI'.comp_aemeasurable H.measurable.aemeasurable
  have hKM (u : ℝ) : (∫ z, K (z-u)) = 1 := by
    have H := measurePreserving_add_right (volume : Measure ℝ) (-u)
    have he := integral_map H.measurable.aemeasurable hKC.aestronglyMeasurable (μ := volume)
    rw [H.map_eq, hM] at he
    exact he.symm
  let E := Ici (r/2)
  have hEh (u : ℝ) : (ambientTerminalNoise s δ u).real E =
      ∫ z in E, K (z-u) := by
    rw [ambient_terminal_noise_density hs hδ u, measureReal_def, withDensity_apply _ measurableSet_Ici,
      ← ofReal_integral_eq_lintegral_ofReal (hKI u).restrict (Eventually.of_forall
        (fun z => (ambient_logistic_gaussian_pos hs hδ (z-u)).le)),
      ENNReal.toReal_ofReal (integral_nonneg (fun z => (ambient_logistic_gaussian_pos hs hδ _).le))]
  obtain ⟨hBg,hTail⟩ := ambient_calibrated_terminal_bounds hδ hβ0 hβ
  rw [hEh 0] at hBg
  simp only [sub_zero] at hBg
  exact ambient_mixture_event_separation hr hR hb hβ0 hβ1 hh hh1 hMass hKC.measurable
    (fun z => (ambient_logistic_gaussian_pos hs hδ z).le) hKI hKM measurableSet_Ici
    hBg (fun u hu => (hEh u) ▸ (hTail u hu.1))

theorem ambient_model_target_projection {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ)
    (hMeas : Measurable (compactHeatDensity μ 1 δ)) :
    let ν := compactModelPrior μ 1
    let prior := Dense.embeddedPrior hd 1 ν
    (smoothed prior δ).map (fun x => x (Fin.castLE hd 0)) =
      volume.withDensity (fun x => ENNReal.ofReal (compactHeatDensity μ 1 δ x)) := by
  let ν := compactModelPrior μ 1
  let _ : IsProbabilityMeasure ν := compactModelPrior_probability μ 1
  have h := Dense.smoothed_map_localPoint hd zero_lt_one hδ ν
  simp only [Dense.localVariance, one_pow, div_one] at h
  have he : (fun x : Euc d => x (Fin.castLE hd 0)) =
      compactScalarCoord ∘ Dense.localPoint hd 1 := by
    funext x
    simp only [Function.comp_apply,Dense.localPoint,inv_one,one_smul,compactScalarCoord_apply]
    rw [Dense.projection_apply]
  change (smoothed (Dense.embeddedPrior hd 1 ν) δ).map
    (fun x => x (Fin.castLE hd 0)) = _
  rw [he, ← Measure.map_map compactScalarCoord.continuous.measurable
    (Dense.measurable_localPoint hd 1),h]
  exact compact_model_project_density μ hδ hMeas

end DiffusionLower.Revision20261203
