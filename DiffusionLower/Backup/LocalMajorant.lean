import DiffusionLower.Backup.LocalComparison
import DiffusionLower.Backup.FinalCalibration

/-! # Measurable local KL majorants from the original score promise
L3/L4 of the reviewed local-majorant contract, released on 2026-10-17.
The earlier conditional error remains an extended kernel integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
namespace DiffusionLower.Backup
variable {d : ℕ}

def localMajorant (π : Measure (Euc d)) (f : Query d → Euc d) (t delta ell : ℝ)
    (y : Euc d) : ℝ≥0∞ :=
  ENNReal.ofReal (4+32*Real.exp 6)*ENNReal.ofReal (idealClippingMajorant π t delta 1 ell y)+
  ENNReal.ofReal (48*Real.exp 6*reverseVariance t delta)*reverseScoreError π f t delta y+
  ENNReal.ofReal (48*Real.exp 6*reverseVariance t delta*(t+delta)^2/t^2+
    (32*Real.exp 2+Real.exp 4)*delta*(t+delta)/t)*
      ENNReal.ofReal (‖physicalScoreError π f (t+delta) y‖^2)

theorem measurable_localMajorant (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {f : Query d → Euc d} (hf : Measurable f)
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (ell : ℝ) :
    Measurable (localMajorant π f t delta ell) :=
  ((measurable_const.mul (measurable_idealClippingMajorant π ht hd 1 ell).ennreal_ofReal).add
    (measurable_const.mul (measurable_reverseScoreError π hπ hf ht hd))).add
      (measurable_const.mul ((measurable_physicalScoreError π hπ hf (add_pos ht hd)).norm.pow_const 2).ennreal_ofReal)

theorem physicalApproxKernel_kl_le_localMajorant_ae (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {field : Field d} {delta0 esc t delta ell : ℝ}
    (hf : IsAdmissibleField d delta0 esc π field) (ht : 0 < t) (hd : 0 < delta)
    (hs : delta0 ≤ t) (hell : 2 ≤ ell) (hgate : idealClippingTheta t delta ell ≤ 1) :
    ∀ᵐ y ∂smoothed π (t+delta), klDiv (reverseKernel π t delta y)
      (physicalApproxKernel field.onQueries t delta 1 y) ≤ localMajorant π field.onQueries t delta ell y := by
  have hkl := (idealClipping_actual_majorant π hπ ht hd (by norm_num : (0:ℝ) ≤ 1) hell hgate).1
  have hR := reverseScoreError_finite_ae π hπ hf ht hd hs
  filter_upwards [hkl,hR] with y hy hRy
  have h := physicalApproxKernel_kl_le_of_ideal_bound π hπ hf.measurable ht hd y hRy
    (idealClippingMajorant_nonneg π t delta 1 ell y) hy
  refine h.trans_eq ?_
  rw [localMajorant,reverseScoreError_eq_ofReal_integral π hπ (f := field.onQueries) hf.measurable ht y hRy]
  have hv := (reverseVariance_pos ht hd).le
  have hJ0 := idealClippingMajorant_nonneg π t delta 1 ell y
  have hR0 : 0 ≤ ∫ x, ‖physicalScoreError π field.onQueries t x‖^2 ∂reverseKernel π t delta y :=
    integral_nonneg fun _ => sq_nonneg _
  rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4+32*Real.exp 6),
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 48*Real.exp 6*reverseVariance t delta),
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 48*Real.exp 6*reverseVariance t delta*(t+delta)^2/t^2+
      (32*Real.exp 2+Real.exp 4)*delta*(t+delta)/t),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  rfl

theorem localMajorant_score_budget {t delta esc tau J : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (htau : 0 ≤ tau) (hJ : J ≤ tau) :
    (4+32*Real.exp 6)*J+(48*Real.exp 6*reverseVariance t delta)*(esc^2/t)+
      (48*Real.exp 6*reverseVariance t delta*(t+delta)^2/t^2+
        (32*Real.exp 2+Real.exp 4)*delta*(t+delta)/t)*(esc^2/(t+delta)) ≤
      backupLocalConstant*(tau+delta/t*esc^2) := by
  have hT := add_pos ht hd
  have he : (48*Real.exp 6*reverseVariance t delta)*(esc^2/t)+
      (48*Real.exp 6*reverseVariance t delta*(t+delta)^2/t^2+
        (32*Real.exp 2+Real.exp 4)*delta*(t+delta)/t)*(esc^2/(t+delta)) =
      (48*Real.exp 6)*(delta/(t+delta))*esc^2+
        (48*Real.exp 6+32*Real.exp 2+Real.exp 4)*(delta/t)*esc^2 := by
    unfold reverseVariance
    field_simp
    ring
  have hfrac : delta/(t+delta) ≤ delta/t := div_le_div_of_nonneg_left hd.le ht (by linarith)
  have hfirst := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hfrac (by positivity : (0:ℝ) ≤ 48*Real.exp 6)) (sq_nonneg esc)
  have hcombined := mul_le_mul_of_nonneg_right backupLocalConstant_dominates_combined_score
    (show 0 ≤ delta/t*esc^2 by positivity)
  have hideal := mul_le_mul_of_nonneg_right backupLocalConstant_dominates.1 htau
  have hJ' := mul_le_mul_of_nonneg_left hJ (by positivity : (0:ℝ) ≤ 4+32*Real.exp 6)
  calc
    _ = (4+32*Real.exp 6)*J+((48*Real.exp 6)*(delta/(t+delta))*esc^2+
      (48*Real.exp 6+32*Real.exp 2+Real.exp 4)*(delta/t)*esc^2) := by rw [← he]; ring
    _ ≤ _ := by nlinarith

/-- Integrating the actual majorant uses the original promises at both physical times. -/
theorem lintegral_localMajorant_le (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {field : Field d} {delta0 esc t delta ell tau : ℝ}
    (hf : IsAdmissibleField d delta0 esc π field) (ht : 0 < t) (hd : 0 < delta)
    (hs : delta0 ≤ t) (htau : 0 ≤ tau) (hgate : idealClippingTheta t delta ell ≤ 1)
    (hJ : (∫ y, idealClippingMajorant π t delta 1 ell y ∂smoothed π (t+delta)) ≤ tau) :
    (∫⁻ y, localMajorant π field.onQueries t delta ell y ∂smoothed π (t+delta)) ≤
      ENNReal.ofReal (backupLocalConstant*(tau+delta/t*esc^2)) := by
  have hT := add_pos ht hd
  have hv := (reverseVariance_pos ht hd).le
  have hmJ := (measurable_idealClippingMajorant π ht hd 1 ell).ennreal_ofReal
  have hmR := measurable_reverseScoreError π hπ (f := field.onQueries) hf.measurable ht hd
  have hme := ((measurable_physicalScoreError π hπ (f := field.onQueries) hf.measurable hT).norm.pow_const 2).ennreal_ofReal
  obtain ⟨hiJ,_⟩ := idealClippingMajorant_integrable_and_bound π ht hd hgate
  have hJi : (∫⁻ y, ENNReal.ofReal (idealClippingMajorant π t delta 1 ell y) ∂smoothed π (t+delta)) ≤
      ENNReal.ofReal tau := by
    rw [← ofReal_integral_eq_lintegral_ofReal hiJ (Filter.Eventually.of_forall
      (idealClippingMajorant_nonneg π t delta 1 ell))]
    exact ENNReal.ofReal_le_ofReal hJ
  have hRi : (∫⁻ y, reverseScoreError π field.onQueries t delta y ∂smoothed π (t+delta)) ≤
      ENNReal.ofReal (esc^2/t) := by
    rw [lintegral_reverseScoreError π hπ (f := field.onQueries) hf.measurable ht hd]
    exact physicalScoreError_lintegral_le π hf ht hs
  have hEi := physicalScoreError_lintegral_le π hf hT (by linarith : delta0 ≤ t+delta)
  change (∫⁻ y, _+_+_ ∂smoothed π (t+delta)) ≤ _
  rw [lintegral_add_left (f := fun y =>
      ENNReal.ofReal (4+32*Real.exp 6)*ENNReal.ofReal (idealClippingMajorant π t delta 1 ell y)+
      ENNReal.ofReal (48*Real.exp 6*reverseVariance t delta)*reverseScoreError π field.onQueries t delta y)
      ((measurable_const.mul hmJ).add (measurable_const.mul hmR)),
    lintegral_add_left (f := fun y => ENNReal.ofReal (4+32*Real.exp 6)*
      ENNReal.ofReal (idealClippingMajorant π t delta 1 ell y)) (measurable_const.mul hmJ),
    lintegral_const_mul _ hmJ,lintegral_const_mul _ hmR,lintegral_const_mul _ hme]
  calc
    _ ≤ ENNReal.ofReal (4+32*Real.exp 6)*ENNReal.ofReal tau+
        ENNReal.ofReal (48*Real.exp 6*reverseVariance t delta)*ENNReal.ofReal (esc^2/t)+
        ENNReal.ofReal (48*Real.exp 6*reverseVariance t delta*(t+delta)^2/t^2+
          (32*Real.exp 2+Real.exp 4)*delta*(t+delta)/t)*ENNReal.ofReal (esc^2/(t+delta)) := by gcongr
    _ = ENNReal.ofReal ((4+32*Real.exp 6)*tau+
        (48*Real.exp 6*reverseVariance t delta)*(esc^2/t)+
        (48*Real.exp 6*reverseVariance t delta*(t+delta)^2/t^2+
          (32*Real.exp 2+Real.exp 4)*delta*(t+delta)/t)*(esc^2/(t+delta))) := by
      rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4+32*Real.exp 6),
        ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 48*Real.exp 6*reverseVariance t delta),
        ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 48*Real.exp 6*reverseVariance t delta*(t+delta)^2/t^2+
          (32*Real.exp 2+Real.exp 4)*delta*(t+delta)/t),
        ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (localMajorant_score_budget ht hd htau le_rfl)

/-- Explicit physical-row majorant package; the actual schedule discharges its clipping gate/budget. -/
theorem localMajorant_spec (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {field : Field d} {delta0 esc t delta ell tau : ℝ}
    (hf : IsAdmissibleField d delta0 esc π field) (ht : 0 < t) (hd : 0 < delta)
    (hs : delta0 ≤ t) (htau : 0 ≤ tau) (hell : 2 ≤ ell)
    (hgate : idealClippingTheta t delta ell ≤ 1)
    (hJ : (∫ y, idealClippingMajorant π t delta 1 ell y ∂smoothed π (t+delta)) ≤ tau) :
    Measurable (localMajorant π field.onQueries t delta ell) ∧
    (∀ᵐ y ∂smoothed π (t+delta), klDiv (reverseKernel π t delta y)
      (physicalApproxKernel field.onQueries t delta 1 y) ≤ localMajorant π field.onQueries t delta ell y) ∧
    (∫⁻ y, localMajorant π field.onQueries t delta ell y ∂smoothed π (t+delta)) ≤
      ENNReal.ofReal (backupLocalConstant*(tau+delta/t*esc^2)) :=
  ⟨measurable_localMajorant π hπ hf.measurable ht hd ell,
    physicalApproxKernel_kl_le_localMajorant_ae π hπ hf ht hd hs hell hgate,
    lintegral_localMajorant_le π hπ hf ht hd hs htau hgate hJ⟩

end DiffusionLower.Backup
