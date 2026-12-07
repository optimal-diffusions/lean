import SqrtDiffusion.Algorithm.V3CorrectorClippingHarmless

/-!
# Entropy between corrector tilts with different clipping radii and scores

`KL(Q₁ ‖ Q₂) = (1/4η) E_{Q₁} ∫ |D₁ - D₂|² dσ` for the actual corrector tilts `Q_i = auxiliaryTilt` with
clipping radii `R_i` and scores `score_i`, and the resulting bound for two clipping radii `R ≤ n` of the
exact score:

`KL(Q*_R ‖ Q*_n) ≤ (1/4η) E_{Q*_R} ∫ |D_unc - D*_R|² dσ`  for every `n ≥ R`

(`clipRadius_klDiv_le`), uniformly in `n`.  Together with the TV convergence of `Q*_n` to the exact
diffusion this proves the clipping comparison of `prop:corrector` in squared Hellinger form.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram
open scoped ENNReal
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

universe u v
variable {ι : Type u} {H : Type v} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (heta : 0 < eta) (hh : 0 ≤ h)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)

/-- **Entropy between two corrector tilts** (clipping radii `R₁, R₂`, scores `score₁, score₂`). -/
theorem corrector_two_tilt_kl (R₁ R₂ : ℝ) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (score₁ score₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hscore₁ : Measurable (Function.uncurry score₁)) (hscore₂ : Measurable (Function.uncurry score₂))
    (μ : Measure H) [IsProbabilityMeasure μ] :
    let Q₁ := auxiliaryTilt hJ s h eta R₁ z m stored score₁ heta hh hR₁ hz hm hp hscore₁ μ
    let Q₂ := auxiliaryTilt hJ s h eta R₂ z m stored score₂ heta hh hR₂ hz hm hp hscore₂ μ
    Integrable (llr Q₁ Q₂) Q₁ ∧
    klDiv Q₁ Q₂ = ENNReal.ofReal (1 / (4 * eta) * ∫ ω,
      (∫ σ in Icc 0 (correctorClock eta h),
        ‖intervalZero (baselineDrift hJ s h eta R₁ z m stored score₁) σ ω -
          intervalZero (baselineDrift hJ s h eta R₂ z m stored score₂) σ ω‖ ^ 2) ∂Q₁) := by
  intro Q₁ Q₂
  have hK₁ : 0 ≤ R₁ / Real.sqrt (2 * eta) := div_nonneg hR₁ (Real.sqrt_nonneg _)
  have hK₂ : 0 ≤ R₂ / Real.sqrt (2 * eta) := div_nonneg hR₂ (Real.sqrt_nonneg _)
  have hmain := brownianEndpointTiltedMeasure_two_tilt_kl (correctorClock_nonneg heta hh) μ
    (brownianCoefficient hJ s h eta R₁ z m stored score₁)
    (brownianCoefficient hJ s h eta R₂ z m stored score₂)
    (isProgressive_brownianCoefficient hJ s h eta R₁ z m stored score₁ heta hh hz hm hp hscore₁)
    (isProgressive_brownianCoefficient hJ s h eta R₂ z m stored score₂ heta hh hz hm hp hscore₂)
    hK₁ hK₂ (norm_brownianCoefficient_le hJ s h eta R₁ z m stored score₁ heta hR₁)
    (norm_brownianCoefficient_le hJ s h eta R₂ z m stored score₂ heta hR₂)
  obtain ⟨hi, hkl⟩ := hmain
  refine ⟨hi, ?_⟩
  rw [show Q₁ = brownianEndpointTiltedMeasure (correctorClock_nonneg heta hh) μ
    (brownianCoefficient hJ s h eta R₁ z m stored score₁)
    (isProgressive_brownianCoefficient hJ s h eta R₁ z m stored score₁ heta hh hz hm hp hscore₁)
    hK₁ (norm_brownianCoefficient_le hJ s h eta R₁ z m stored score₁ heta hR₁) 1 from rfl,
    show Q₂ = brownianEndpointTiltedMeasure (correctorClock_nonneg heta hh) μ
    (brownianCoefficient hJ s h eta R₂ z m stored score₂)
    (isProgressive_brownianCoefficient hJ s h eta R₂ z m stored score₂ heta hh hz hm hp hscore₂)
    hK₂ (norm_brownianCoefficient_le hJ s h eta R₂ z m stored score₂ heta hR₂) 1 from rfl, hkl]
  congr 1
  have hs : (Real.sqrt (2 * eta)) ^ 2 = 2 * eta := Real.sq_sqrt (by positivity)
  have hpt : ∀ ω, brownianFieldEnergy (intervalZero (fun t ω =>
      brownianCoefficient hJ s h eta R₁ z m stored score₁ t ω -
        brownianCoefficient hJ s h eta R₂ z m stored score₂ t ω)) ω =
      (2 * eta)⁻¹ * ∫ σ in Icc 0 (correctorClock eta h),
        ‖intervalZero (baselineDrift hJ s h eta R₁ z m stored score₁) σ ω -
          intervalZero (baselineDrift hJ s h eta R₂ z m stored score₂) σ ω‖ ^ 2 := by
    intro ω
    unfold brownianFieldEnergy
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc (fun σ hσ => ?_)
    simp only [intervalZero, dite_eq_left hσ, brownianCoefficient, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, hs]
  simp only [hpt, integral_const_mul]
  ring

omit [MeasurableSpace H] in
/-- Two radial clippings of the same vector differ by at most the excess over the smaller radius. -/
theorem norm_correctorClip_sub_correctorClip_le {R₁ R₂ : ℝ} (h₁ : 0 ≤ R₁) (h₁₂ : R₁ ≤ R₂)
    (v : EuclideanSpace ℝ ι) :
    ‖correctorClip R₁ v - correctorClip R₂ v‖ ≤ max (‖v‖ - R₁) 0 := by
  have h₂ : 0 ≤ R₂ := h₁.trans h₁₂
  by_cases hv₁ : ‖v‖ ≤ R₁
  · rw [correctorClip_of_norm_le hv₁, correctorClip_of_norm_le (hv₁.trans h₁₂), sub_self, norm_zero]
    exact le_max_right _ _
  · rw [not_le] at hv₁
    have hn : 0 < ‖v‖ := h₁.trans_lt hv₁
    by_cases hv₂ : ‖v‖ ≤ R₂
    · rw [correctorClip_of_norm_le hv₂, norm_sub_rev, norm_sub_correctorClip_v3 h₁]
    · rw [not_le] at hv₂
      rw [correctorClip_of_norm_gt hv₁, correctorClip_of_norm_gt hv₂, ← sub_smul, norm_smul,
        Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne',
        abs_of_nonpos (by linarith)]
      exact le_trans (by linarith) (le_max_left _ _)

theorem ofReal_integral_le_lintegral_ofReal' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf0)]
  · rw [integral_undef hi]; simp

/-- **Clipping radii comparison.**  For the exact score and radii `0 ≤ R ≤ n`,
`KL(Q*_R ‖ Q*_n) ≤ (1/4η) E_{Q*_R} ∫ |D_unc - D*_R|² dσ`, uniformly in `n`. -/
theorem clipRadius_klDiv_le (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (R n : ℝ) (hR : 0 ≤ R) (hRn : R ≤ n) (μ : Measure H) [IsProbabilityMeasure μ] :
    klDiv (auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
        (measurable_exactVarianceScore prior) μ)
      (auxiliaryTilt hJ s h eta n z m stored (exactVarianceScore prior) heta hh (hR.trans hRn) hz hm hp
        (measurable_exactVarianceScore prior) μ) ≤
      ENNReal.ofReal (1 / (4 * eta)) * ∫⁻ ω, clippingEnergy hJ s h eta R z m stored prior ω
        ∂(auxiliaryTilt hJ s h eta R z m stored (exactVarianceScore prior) heta hh hR hz hm hp
          (measurable_exactVarianceScore prior) μ) := by
  have hkl := (corrector_two_tilt_kl hJ s h eta z m stored heta hh hz hm hp R n hR (hR.trans hRn)
    (exactVarianceScore prior) (exactVarianceScore prior) (measurable_exactVarianceScore prior)
    (measurable_exactVarianceScore prior) μ).2
  rw [hkl, ENNReal.ofReal_mul (by positivity)]
  gcongr
  refine (ofReal_integral_le_lintegral_ofReal' _ _ (fun ω => integral_nonneg (fun _ => sq_nonneg _))).trans ?_
  refine lintegral_mono fun ω => ?_
  refine (ofReal_integral_le_lintegral_ofReal' _ _ (fun σ => sq_nonneg _)).trans ?_
  unfold clippingEnergy
  refine setLIntegral_mono' measurableSet_Icc (fun σ hσ => ?_)
  apply ENNReal.ofReal_le_ofReal
  have hmem : σ ∈ Icc 0 (correctorClock eta h) := hσ
  have e1 : intervalZero (unclippedBaselineDrift hJ s h eta z m stored prior) σ ω =
      unclippedBaselineDrift hJ s h eta z m stored prior ⟨σ, hmem⟩ ω := intervalZero_of_mem _ ⟨σ, hmem⟩ ω
  have e2 : ∀ r, intervalZero (baselineDrift hJ s h eta r z m stored (exactVarianceScore prior)) σ ω =
      baselineDrift hJ s h eta r z m stored (exactVarianceScore prior) ⟨σ, hmem⟩ ω :=
    fun r => intervalZero_of_mem _ ⟨σ, hmem⟩ ω
  rw [e1, e2, e2]
  have hA := norm_unclipped_sub_baseline hJ s h eta R z m stored prior hR ⟨σ, hmem⟩ ω
  have hB : ‖baselineDrift hJ s h eta R z m stored (exactVarianceScore prior) ⟨σ, hmem⟩ ω -
      baselineDrift hJ s h eta n z m stored (exactVarianceScore prior) ⟨σ, hmem⟩ ω‖ ≤
      Real.exp (-eta * correctorInverseClock eta σ) *
        max (‖remainingDriftField hJ s h eta z m stored prior ⟨σ, hmem⟩ ω‖ - R) 0 := by
    rw [baselineDrift_exact_eq, baselineDrift_exact_eq, ← smul_sub,
      norm_smul_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_correctorClip_sub_correctorClip_le hR hRn _) (Real.exp_pos _).le
  have hA' : ‖unclippedBaselineDrift hJ s h eta z m stored prior ⟨σ, hmem⟩ ω -
      baselineDrift hJ s h eta R z m stored (exactVarianceScore prior) ⟨σ, hmem⟩ ω‖ =
      Real.exp (-eta * correctorInverseClock eta σ) *
        max (‖remainingDriftField hJ s h eta z m stored prior ⟨σ, hmem⟩ ω‖ - R) 0 := hA
  rw [hA']
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2

end SqrtDiffusion.Algorithm.Execution.CorrectorV3

