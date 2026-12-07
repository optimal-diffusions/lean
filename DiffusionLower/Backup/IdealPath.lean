import DiffusionLower.Backup.ReverseKernel
import DiffusionLower.Backup.GaussianArc
import SqrtDiffusion.Channel.CovarianceDerivative
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact potential and the genuine Gaussian arc path integral

CCDR26 v2, Appendix F: the exact-score potential and deterministic path identity.
The precise contract was independently reviewed by `backup_reuse` and released
by the coordinator on 2026-10-17 (source dependencies, Section 11).
The potential's exponential integrability and its literal reverse-row tilt
identity are proved from the already normalized reverse density. Auxiliary
Gaussian Fubini and clipping estimates are separate downstream obligations.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace DiffusionLower.Backup

variable {d : ℕ}

def idealCenter (π : Measure (Euc d)) (t delta : ℝ) (y : Euc d) : Euc d :=
  y+delta • exactScore π (t+delta) y

def idealPotential (π : Measure (Euc d)) (t delta : ℝ) (y x : Euc d) : ℝ :=
  Real.log (smoothedDensity π t x)+‖x‖^2/(2*t)-
    ⟪Dense.PhysicalChannel.posteriorMean π (t+delta) y,x⟫/t

def idealWeight (π : Measure (Euc d)) (t delta : ℝ) (y : Euc d)
    (r : ℝ) (p : Euc d × (Euc d × Euc d)) : ℝ :=
  t⁻¹*⟪gaussianArcVelocity r p,
    Dense.PhysicalChannel.posteriorMean π t (gaussianArc r p)-
      Dense.PhysicalChannel.posteriorMean π (t+delta) y⟫

theorem continuous_physicalMean (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t : ℝ} (ht : 0 < t) :
    Continuous (Dense.PhysicalChannel.posteriorMean π t) := by
  have he : Dense.PhysicalChannel.posteriorMean π t = fun x =>
      Real.sqrt t • SqrtDiffusion.Channel.posteriorMean π
        (SqrtDiffusion.Channel.varianceToLogSNR t) ((Real.sqrt t)⁻¹ • x) := by
    funext x
    have h := physicalMean_normalized π ht ((Real.sqrt t)⁻¹ • x)
    simpa only [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne',one_smul] using h
  rw [he]
  have hm : Continuous (SqrtDiffusion.Channel.posteriorMean π
      (SqrtDiffusion.Channel.varianceToLogSNR t)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (SqrtDiffusion.Channel.hasFDerivAt_posteriorMean π hπ _ x).continuousAt
  exact (hm.comp (show Continuous (fun x : Euc d => (Real.sqrt t)⁻¹ • x) by fun_prop)).const_smul (Real.sqrt t)

theorem idealCenter_eq (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    idealCenter π t delta y = (t/(t+delta)) • y+
      (delta/(t+delta)) • Dense.PhysicalChannel.posteriorMean π (t+delta) y := by
  rw [idealCenter,Dense.PhysicalChannel.exactScore_eq π hπ (add_pos ht hd)]
  simp only [smul_sub,smul_smul]
  have hs : t/(t+delta)+delta*(t+delta)⁻¹=1 := by field_simp
  have hc : t/(t+delta)=1-delta*(t+delta)⁻¹ := by linarith
  rw [hc]
  simp only [sub_smul,one_smul,div_eq_mul_inv]
  module

theorem idealPotential_path_derivative (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t)
    (y : Euc d) (p : Euc d × (Euc d × Euc d)) (r : ℝ) :
    HasDerivAt (fun s => idealPotential π t delta y (gaussianArc s p))
      (idealWeight π t delta y r p) r := by
  have ha := gaussianArc_derivative p r
  have hq := (Dense.PhysicalChannel.hasFDerivAt_smoothedDensity π hπ ht
    (gaussianArc r p)).comp_hasDerivAt r ha
  have hlog := hq.log (Dense.PhysicalChannel.smoothedDensity_pos π ht _).ne'
  have hn := (ha.inner ℝ ha).div_const (2*t)
  have hl := ((hasDerivAt_const r
    (Dense.PhysicalChannel.posteriorMean π (t+delta) y)).inner ℝ ha).div_const t
  have hh := (hlog.add hn).sub hl
  simp only [innerSL_apply_apply,real_inner_smul_left,inner_sub_left,
    inner_zero_left,Function.comp_apply] at hh
  convert hh using 1
  · funext s
    simp only [idealPotential,real_inner_self_eq_norm_sq,Pi.add_apply,Pi.sub_apply]
  · unfold idealWeight
    simp only [inner_sub_right]
    field_simp [(Dense.PhysicalChannel.smoothedDensity_pos π ht _).ne',ht.ne']
    simp only [real_inner_comm]
    ring

theorem continuous_idealWeight (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t)
    (y : Euc d) (p : Euc d × (Euc d × Euc d)) :
    Continuous (fun r => idealWeight π t delta y r p) := by
  have ha : Continuous (fun r => gaussianArc r p) :=
    continuous_iff_continuousAt.mpr fun r => (gaussianArc_derivative p r).continuousAt
  have hv : Continuous (fun r => gaussianArcVelocity r p) := by
    unfold gaussianArcVelocity arcADot arcBDot arcTheta
    fun_prop
  exact continuous_const.mul (hv.inner
    (((continuous_physicalMean π hπ ht).comp ha).sub continuous_const))

/-- The exact path integral, before any unbounded auxiliary expectation is exchanged. -/
theorem idealWeight_integral (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t)
    (y : Euc d) (p : Euc d × (Euc d × Euc d)) :
    IntervalIntegrable (fun r => idealWeight π t delta y r p) volume 0 1 ∧
      (∫ r in (0:ℝ)..1, idealWeight π t delta y r p) =
        idealPotential π t delta y p.1-idealPotential π t delta y (p.2.1+p.2.2) := by
  have hi : IntervalIntegrable (fun r => idealWeight π t delta y r p) volume 0 1 :=
    (continuous_idealWeight π hπ ht y p).intervalIntegrable 0 1
  refine ⟨hi,?_⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => idealPotential_path_derivative π hπ ht y p r) hi
  simpa only [(gaussianArc_endpoints p).1,(gaussianArc_endpoints p).2] using he

theorem measurable_idealPotential (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (t delta : ℝ) (y : Euc d) : Measurable (idealPotential π t delta y) := by
  have hq := (Dense.PhysicalChannel.measurable_smoothedDensity π).comp
    (show Measurable (fun x : Euc d => (t,x)) by fun_prop)
  exact (hq.log.add (by fun_prop)).sub (by fun_prop)

def idealDensityConstant (π : Measure (Euc d)) (t delta : ℝ) (y : Euc d) : ℝ :=
  ((2*Real.pi*reverseVariance t delta)^(-(d:ℝ)/2)/
    (2*Real.pi*delta)^(-(d:ℝ)/2))*Real.exp (‖y‖^2/(2*delta)-‖idealCenter π t delta y‖^2/(2*reverseVariance t delta))*
    smoothedDensity π (t+delta) y

theorem idealDensityConstant_pos (π : Measure (Euc d)) [IsProbabilityMeasure π]
    {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    0 < idealDensityConstant π t delta y := by
  unfold idealDensityConstant
  have hv := reverseVariance_pos ht hd
  have hq := Dense.PhysicalChannel.smoothedDensity_pos π (add_pos ht hd) y
  positivity

/-- Exact unnormalized density identity, with a positive finite scalar normalizer. -/
theorem idealPotential_density_identity (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta)
    (y x : Euc d) :
    gaussianKernel d (reverseVariance t delta) (x-idealCenter π t delta y)*
        Real.exp (idealPotential π t delta y x) =
      idealDensityConstant π t delta y*reverseDensity π t delta y x := by
  have hT := add_pos ht hd
  have hv := reverseVariance_pos ht hd
  have hq := Dense.PhysicalChannel.smoothedDensity_pos π ht x
  have hQ := Dense.PhysicalChannel.smoothedDensity_pos π hT y
  have hs : -‖x-idealCenter π t delta y‖^2/(2*reverseVariance t delta)+
      ‖x‖^2/(2*t)-⟪Dense.PhysicalChannel.posteriorMean π (t+delta) y,x⟫/t =
      ‖y‖^2/(2*delta)-‖idealCenter π t delta y‖^2/(2*reverseVariance t delta)-
        ‖y-x‖^2/(2*delta) := by
    rw [idealCenter_eq π hπ ht hd]
    simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm y x,real_inner_comm (Dense.PhysicalChannel.posteriorMean π (t+delta) y) x]
    unfold reverseVariance
    field_simp
    ring
  have he : -‖x-idealCenter π t delta y‖^2/(2*reverseVariance t delta)+
      idealPotential π t delta y x = Real.log (smoothedDensity π t x)+
        ((‖y‖^2/(2*delta)-‖idealCenter π t delta y‖^2/(2*reverseVariance t delta))+
          (-‖y-x‖^2/(2*delta))) := by
    unfold idealPotential
    simp only [neg_div] at hs ⊢
    linarith [hs]
  calc
    _ = (2*Real.pi*reverseVariance t delta)^(-(d:ℝ)/2)*
        Real.exp (-‖x-idealCenter π t delta y‖^2/(2*reverseVariance t delta)+
          idealPotential π t delta y x) := by
      unfold gaussianKernel
      rw [Real.exp_add]
      ring
    _ = (2*Real.pi*reverseVariance t delta)^(-(d:ℝ)/2)*
        (smoothedDensity π t x*(
          Real.exp (‖y‖^2/(2*delta)-‖idealCenter π t delta y‖^2/(2*reverseVariance t delta))*
            Real.exp (-‖y-x‖^2/(2*delta)))) := by
      rw [he,Real.exp_add,Real.exp_log hq,Real.exp_add]
    _ = _ := by
      unfold idealDensityConstant reverseDensity gaussianKernel
      have hA : (2*Real.pi*delta)^(-(d:ℝ)/2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp

theorem arcGaussian_eq_density {v : ℝ} (hv : 0 < v) (m : Euc d) :
    arcGaussian m v = volume.withDensity
      (fun x => ENNReal.ofReal (gaussianKernel d v (x-m))) := by
  rw [arcGaussian,← smoothed_dirac,Ambiguity.smoothed_dirac_eq_withDensity hv]

theorem lintegral_idealPotential_exp (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (idealPotential π t delta y x))
      ∂arcGaussian (idealCenter π t delta y) (reverseVariance t delta)) =
      ENNReal.ofReal (idealDensityConstant π t delta y) := by
  have hm := (measurable_idealPotential π t delta y).exp.ennreal_ofReal
  have hg : Measurable (fun x : Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (x-idealCenter π t delta y))) := by
    unfold gaussianKernel
    fun_prop
  rw [arcGaussian_eq_density (reverseVariance_pos ht hd),
    lintegral_withDensity_eq_lintegral_mul _ hg hm]
  have he (x : Euc d) : ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (x-idealCenter π t delta y))*
        ENNReal.ofReal (Real.exp (idealPotential π t delta y x)) =
      ENNReal.ofReal (idealDensityConstant π t delta y)*
        ENNReal.ofReal (reverseDensity π t delta y x) := by
    rw [← ENNReal.ofReal_mul (gaussianKernel_pos (reverseVariance_pos ht hd) _).le,
      idealPotential_density_identity π hπ ht hd,
      ENNReal.ofReal_mul (idealDensityConstant_pos π ht hd y).le]
  simp only [Pi.mul_apply]
  simp_rw [he]
  rw [lintegral_const_mul _ (f := fun x : Euc d => ENNReal.ofReal (reverseDensity π t delta y x))
    ((measurable_reverseDensity π t delta).comp
      (show Measurable (fun x : Euc d => (y,x)) by fun_prop)).ennreal_ofReal,
    lintegral_reverseDensity_one π ht hd,mul_one]

/-- Actual exponential integrability precedes all real normalization calculations. -/
theorem idealPotential_exp_integrable (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    Integrable (fun x => Real.exp (idealPotential π t delta y x))
      (arcGaussian (idealCenter π t delta y) (reverseVariance t delta)) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_idealPotential π t delta y).exp.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).mp
  rw [lintegral_idealPotential_exp π hπ ht hd]
  exact ENNReal.ofReal_ne_top

theorem integral_idealPotential_exp (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    (∫ x, Real.exp (idealPotential π t delta y x)
      ∂arcGaussian (idealCenter π t delta y) (reverseVariance t delta)) =
      idealDensityConstant π t delta y := by
  have hi := idealPotential_exp_integrable π hπ ht hd y
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
  rw [lintegral_idealPotential_exp π hπ ht hd] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (Real.exp_pos _).le)
    (idealDensityConstant_pos π ht hd y).le).mp he

/-- The literal reverse row is the exact potential tilt of its genuine Gaussian proposal. -/
theorem reverseKernel_eq_ideal_tilt (π : Measure (Euc d)) [IsProbabilityMeasure π]
    (hπ : MemLp id 2 π) {t delta : ℝ} (ht : 0 < t) (hd : 0 < delta) (y : Euc d) :
    reverseKernel π t delta y =
      (arcGaussian (idealCenter π t delta y) (reverseVariance t delta)).tilted
        (idealPotential π t delta y) := by
  have hg : Measurable (fun x : Euc d => ENNReal.ofReal
      (gaussianKernel d (reverseVariance t delta) (x-idealCenter π t delta y))) := by
    unfold gaussianKernel
    fun_prop
  have hh : Measurable (fun x => ENNReal.ofReal (Real.exp (idealPotential π t delta y x)/
      idealDensityConstant π t delta y)) :=
    ((measurable_idealPotential π t delta y).exp.div_const _).ennreal_ofReal
  rw [reverseKernel_apply,Measure.tilted,integral_idealPotential_exp π hπ ht hd,
    arcGaussian_eq_density (reverseVariance_pos ht hd),← withDensity_mul _ hg hh]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gaussianKernel_pos (reverseVariance_pos ht hd) _).le]
  congr 1
  rw [← mul_div_assoc,idealPotential_density_identity π hπ ht hd]
  exact (mul_div_cancel_left₀ _ (idealDensityConstant_pos π ht hd y).ne').symm

end DiffusionLower.Backup
