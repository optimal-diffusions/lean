import DiffusionLower.Cloud.Dilation
import DiffusionLower.Dense.PhysicalChannel
import SqrtDiffusion.Algorithm.Execution.InitializationEntropy

/-!
# Physical score evaluations in variance-preserving coordinates

Source: `main_lower.tex`, Proposition `prop:backup-feasibility`. These exact
law, score-error, initialization-entropy and output-dilation identities do not
assert the CCDR transition error or the existence of the complete sampler.
The supplied field is arbitrary Borel; its only accuracy assumption is the
original normalized score error at the actual physical variance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace DiffusionLower.Backup

variable {d : ℕ}

def effectiveVariance (a sigma : ℝ) : ℝ := sigma^2 / a^2

def vpLaw (π : Measure (Euc d)) (a sigma : ℝ) : Measure (Euc d) :=
  smoothed (Cloud.dilate a π) (sigma^2)

def vpDensity (π : Measure (Euc d)) (a sigma : ℝ) : Euc d → ℝ :=
  smoothedDensity (Cloud.dilate a π) (sigma^2)

def vpExactScore (π : Measure (Euc d)) (a sigma : ℝ) : Euc d → Euc d :=
  exactScore (Cloud.dilate a π) (sigma^2)

def vpScore (field : Field d) (a sigma : ℝ) (x : Euc d) : Euc d :=
  a⁻¹ • field (effectiveVariance a sigma) (a⁻¹ • x)

def gaussianInitialization (sigma : ℝ) : Measure (Euc d) :=
  (stdGaussian (Euc d)).map (fun g => sigma • g)

theorem effectiveVariance_pos {a sigma : ℝ} (ha : 0 < a) (hs : 0 < sigma) :
    0 < effectiveVariance a sigma := div_pos (sq_pos_of_pos hs) (sq_pos_of_pos ha)

theorem vpLaw_eq_product (π : Measure (Euc d)) [SFinite π]
    {a sigma : ℝ} (hs : 0 < sigma) :
    vpLaw π a sigma = (π.prod (stdGaussian (Euc d))).map
      (fun p => a • p.1 + sigma • p.2) := by
  unfold vpLaw smoothed Cloud.dilate
  rw [show (stdGaussian (Euc d)) =
    (stdGaussian (Euc d)).map (id : Euc d → Euc d) from Measure.map_id.symm,
    Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_map (by fun_prop) (by fun_prop), Real.sqrt_sq hs.le]
  simp only [Measure.map_id]
  rfl

theorem vpLaw_eq_dilate (π : Measure (Euc d)) [SFinite π]
    {a sigma : ℝ} (ha : 0 < a) (hs : 0 < sigma) :
    vpLaw π a sigma = Cloud.dilate a (smoothed π (effectiveVariance a sigma)) :=
  Cloud.smoothed_dilate ha (sq_pos_of_pos hs) π

theorem vpDensity_eq (π : Measure (Euc d)) {a sigma : ℝ}
    (ha : 0 < a) (hs : 0 < sigma) (x : Euc d) :
    vpDensity π a sigma x = a ^ (-(d : ℝ)) *
      smoothedDensity π (effectiveVariance a sigma) (a⁻¹ • x) :=
  Cloud.smoothedDensity_dilate ha (sq_pos_of_pos hs) π x

theorem vpExactScore_eq (π : Measure (Euc d)) {a sigma : ℝ}
    (ha : 0 < a) (hs : 0 < sigma) (x : Euc d) :
    vpExactScore π a sigma x =
      a⁻¹ • exactScore π (effectiveVariance a sigma) (a⁻¹ • x) :=
  Cloud.exactScore_dilate ha (sq_pos_of_pos hs) π x

instance vpLaw_probability (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (a sigma : ℝ) : IsProbabilityMeasure (vpLaw π a sigma) := by
  have : IsProbabilityMeasure (Cloud.dilate a π) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact isProbabilityMeasure_smoothed _ _

theorem vpLaw_eq_withDensity (π : Measure (Euc d)) [IsFiniteMeasure π]
    {a sigma : ℝ} (hs : 0 < sigma) :
    vpLaw π a sigma = volume.withDensity (fun x => ENNReal.ofReal (vpDensity π a sigma x)) := by
  have : IsFiniteMeasure (Cloud.dilate a π) := by unfold Cloud.dilate; infer_instance
  exact Dense.PhysicalChannel.smoothed_eq_withDensity _ (sq_pos_of_pos hs)

theorem vpDensity_pos (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {a sigma : ℝ} (hs : 0 < sigma) (x : Euc d) : 0 < vpDensity π a sigma x := by
  have : IsProbabilityMeasure (Cloud.dilate a π) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  exact Dense.PhysicalChannel.smoothedDensity_pos _ (sq_pos_of_pos hs) x

theorem measurable_vpScore {field : Field d}
    (hf : Measurable (Function.uncurry field)) (a sigma : ℝ) :
    Measurable (vpScore field a sigma) := by
  unfold vpScore
  fun_prop

theorem measurable_vpScore_joint {field : Field d}
    (hf : Measurable (Function.uncurry field)) :
    Measurable (fun p : (ℝ × ℝ) × Euc d => vpScore field p.1.1 p.1.2 p.2) := by
  unfold vpScore effectiveVariance
  fun_prop

theorem vpScore_error_identity (π : Measure (Euc d)) [SFinite π]
    (field : Field d) {a sigma : ℝ} (ha : 0 < a) (hs : 0 < sigma) :
    ENNReal.ofReal (sigma^2) *
      (∫⁻ x, ENNReal.ofReal (‖vpScore field a sigma x - vpExactScore π a sigma x‖^2)
        ∂vpLaw π a sigma) =
      ENNReal.ofReal (effectiveVariance a sigma) *
      ∫⁻ x, ENNReal.ofReal
        (‖field (effectiveVariance a sigma) x - exactScore π (effectiveVariance a sigma) x‖^2)
        ∂smoothed π (effectiveVariance a sigma) := by
  have h := Cloud.scoreError_dilate ha (sq_pos_of_pos hs) π field
  change (∫⁻ x, ENNReal.ofReal (‖vpScore field a sigma x - vpExactScore π a sigma x‖^2)
    ∂vpLaw π a sigma) = _ at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg sigma)]
  rfl

theorem vpScore_error_normalized_le {π : Measure (Euc d)} [SFinite π]
    {field : Field d} {delta esc a sigma : ℝ}
    (hf : IsAdmissibleField d delta esc π field) (ha : 0 < a) (hs : 0 < sigma)
    (ht : delta ≤ effectiveVariance a sigma) :
    ENNReal.ofReal (sigma^2) *
      (∫⁻ x, ENNReal.ofReal (‖vpScore field a sigma x - vpExactScore π a sigma x‖^2)
        ∂vpLaw π a sigma) ≤ ENNReal.ofReal (esc^2) := by
  rw [vpScore_error_identity π field ha hs]
  exact hf.score_error _ ht

theorem vpScore_error_le {π : Measure (Euc d)} [SFinite π]
    {field : Field d} {delta esc a sigma : ℝ}
    (hf : IsAdmissibleField d delta esc π field) (ha : 0 < a) (hs : 0 < sigma)
    (ht : delta ≤ effectiveVariance a sigma) :
    (∫⁻ x, ENNReal.ofReal (‖vpScore field a sigma x - vpExactScore π a sigma x‖^2)
      ∂vpLaw π a sigma) ≤ ENNReal.ofReal (esc^2/sigma^2) := by
  have hpos : 0 < ENNReal.ofReal (sigma^2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs)
  have h := mul_le_mul' (le_refl ((ENNReal.ofReal (sigma^2))⁻¹))
    (vpScore_error_normalized_le hf ha hs ht)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' ENNReal.ofReal_ne_top, one_mul] at h
  convert h using 1
  rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hs),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg sigma))]
  congr 1
  ring

theorem klDiv_dilate (P Q : Measure (Euc d)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c : ℝ} (hc : c ≠ 0) :
    klDiv (Cloud.dilate c P) (Cloud.dilate c Q) = klDiv P Q := by
  apply le_antisymm (klDiv_map_le P Q (by fun_prop))
  have : IsFiniteMeasure (Cloud.dilate c P) := by unfold Cloud.dilate; infer_instance
  have : IsFiniteMeasure (Cloud.dilate c Q) := by unfold Cloud.dilate; infer_instance
  have h := klDiv_map_le (Cloud.dilate c P) (Cloud.dilate c Q)
    (show Measurable (fun x : Euc d => c⁻¹ • x) by fun_prop)
  have he (μ : Measure (Euc d)) : (Cloud.dilate c μ).map (fun x => c⁻¹ • x) = μ := by
    rw [Cloud.dilate, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, smul_smul, inv_mul_cancel₀ hc]
  rwa [he P, he Q] at h

instance gaussianInitialization_probability (sigma : ℝ) :
    IsProbabilityMeasure (gaussianInitialization (d := d) sigma) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem vpLaw_eq_scaledOutput (π : Measure (Euc d)) [SFinite π]
    {a sigma : ℝ} (hs : 0 < sigma) :
    vpLaw π a sigma = Cloud.dilate sigma
      (SqrtDiffusion.Channel.scaledOutput π (a/sigma)) := by
  rw [vpLaw_eq_product π hs]
  unfold Cloud.dilate SqrtDiffusion.Channel.scaledOutput
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [smul_add, smul_smul, hs.ne', mul_div_cancel₀]

theorem vpInitialization_kl_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {a sigma : ℝ} (hs : 0 < sigma) :
    klDiv (vpLaw π a sigma) (gaussianInitialization sigma) ≤
      ENNReal.ofReal ((a^2/(2*sigma^2)) * ∫ x, ‖x‖^2 ∂π) := by
  rw [vpLaw_eq_scaledOutput π hs]
  change klDiv (Cloud.dilate sigma (SqrtDiffusion.Channel.scaledOutput π (a/sigma)))
    (Cloud.dilate sigma (stdGaussian (Euc d))) ≤ _
  rw [klDiv_dilate _ _ hs.ne']
  convert SqrtDiffusion.Algorithm.Execution.klDiv_scaledOutput_initialization_le π hπ (a/sigma)
    using 1
  congr 2
  ring

theorem admissible_integrable_norm_sq {π : Measure (Euc d)} {dstar delta : ℝ}
    (hπ : IsAdmissiblePrior d dstar delta π) : Integrable (fun x => ‖x‖^2) π := by
  exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖x‖)).mp
      (ne_top_of_le_ne_top (by simp) hπ.second_moment)

theorem admissible_memLp_two {π : Measure (Euc d)} {dstar delta : ℝ}
    (hπ : IsAdmissiblePrior d dstar delta π) : MemLp id 2 π :=
  (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (admissible_integrable_norm_sq hπ)

theorem admissible_integral_norm_sq_le {π : Measure (Euc d)} {dstar delta : ℝ}
    (hπ : IsAdmissiblePrior d dstar delta π) : (∫ x, ‖x‖^2 ∂π) ≤ (d : ℝ) := by
  have he := ofReal_integral_eq_lintegral_ofReal (admissible_integrable_norm_sq hπ)
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖x‖)
  have hb : ENNReal.ofReal (∫ x, ‖x‖^2 ∂π) ≤ ENNReal.ofReal (d : ℝ) := by
    rw [he]
    simpa using hπ.second_moment
  exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg d)).mp hb

theorem vpInitialization_kl_admissible {π : Measure (Euc d)} {dstar delta a sigma : ℝ}
    (hπ : IsAdmissiblePrior d dstar delta π) (ha : 0 < a) (hs : 0 < sigma) :
    klDiv (vpLaw π a sigma) (gaussianInitialization sigma) ≤
      ENNReal.ofReal ((d : ℝ)/(2*effectiveVariance a sigma)) := by
  let := hπ.isProbability
  refine (vpInitialization_kl_le π (admissible_memLp_two hπ) hs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    (a^2/(2*sigma^2)) * (∫ x, ‖x‖^2 ∂π) ≤ (a^2/(2*sigma^2)) * d :=
      mul_le_mul_of_nonneg_left (admissible_integral_norm_sq_le hπ) (by positivity)
    _ = _ := by unfold effectiveVariance; field_simp

def earlyDilation (delta : ℝ) : ℝ := Real.sqrt (1+delta)

def earlyMean (delta : ℝ) : ℝ := (earlyDilation delta)⁻¹

def earlyNoise (delta : ℝ) : ℝ := Real.sqrt (delta/(1+delta))

theorem earlyDilation_pos {delta : ℝ} (hd : 0 < delta) : 0 < earlyDilation delta := by
  unfold earlyDilation
  positivity

theorem earlyMean_pos {delta : ℝ} (hd : 0 < delta) : 0 < earlyMean delta :=
  inv_pos.mpr (earlyDilation_pos hd)

theorem earlyNoise_pos {delta : ℝ} (hd : 0 < delta) : 0 < earlyNoise delta := by
  unfold earlyNoise
  positivity

theorem early_effectiveVariance {delta : ℝ} (hd : 0 < delta) :
    effectiveVariance (earlyMean delta) (earlyNoise delta) = delta := by
  have h : 0 < 1+delta := by positivity
  unfold effectiveVariance earlyNoise earlyMean earlyDilation
  rw [Real.sq_sqrt (by positivity), inv_pow, Real.sq_sqrt h.le]
  field_simp

theorem earlyTarget_dilate (π : Measure (Euc d)) [SFinite π]
    {delta : ℝ} (hd : 0 < delta) :
    Cloud.dilate (earlyDilation delta) (vpLaw π (earlyMean delta) (earlyNoise delta)) =
      smoothed π delta := by
  rw [vpLaw_eq_dilate π (earlyMean_pos hd) (earlyNoise_pos hd), early_effectiveVariance hd]
  unfold Cloud.dilate
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, earlyMean, smul_smul,
    mul_inv_cancel₀ (earlyDilation_pos hd).ne']

theorem earlyTarget_output_kl (π Q : Measure (Euc d)) [IsProbabilityMeasure π]
    [IsProbabilityMeasure Q] {delta : ℝ} (hd : 0 < delta) :
    klDiv (smoothed π delta) (Cloud.dilate (earlyDilation delta) Q) =
      klDiv (vpLaw π (earlyMean delta) (earlyNoise delta)) Q := by
  rw [← earlyTarget_dilate π hd]
  exact klDiv_dilate _ _ (earlyDilation_pos hd).ne'

end DiffusionLower.Backup
