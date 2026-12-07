import DiffusionLower.Ambiguity.GaussianDecoder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The exact standard Gaussian moments needed for the small-noise reconstruction. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace DiffusionLower.Ambiguity.Revised

abbrev standardReal : Measure ℝ := gaussianReal 0 1

def affineTailConstant : ℝ :=
  Real.sqrt (∫ g : ℝ, g^4 ∂standardReal)

theorem affineTailConstant_nonneg : 0 ≤ affineTailConstant := Real.sqrt_nonneg _

theorem integrable_std_real_sq : Integrable (fun g : ℝ => g^2) standardReal := by
  have hm := (memLp_id_gaussianReal (μ:=(0:ℝ)) (v:=(1:ℝ≥0)) (2:ℝ≥0)).integrable_norm_pow'
  simpa only [NNReal.coe_ofNat,id_eq,Real.norm_eq_abs,sq_abs] using hm

theorem integral_std_real_sq :
    (∫ g : ℝ, g^2 ∂standardReal) = 1 := by
  have h := variance_eq_integral (μ:=standardReal)
    (X:=id) measurable_id.aemeasurable
  rw [variance_id_gaussianReal] at h
  change (1:ℝ) = ∫ g : ℝ, (g-(∫ x : ℝ, x ∂gaussianReal 0 1))^2 ∂standardReal at h
  rw [integral_id_gaussianReal] at h
  simpa only [sub_zero] using h.symm

theorem tail_sq_upper {v : ℝ} (hv : 0 ≤ v) :
    (∫ g : ℝ, (Set.Ici v).indicator (fun z : ℝ => z^2) g ∂standardReal) ≤
      affineTailConstant*Real.exp (-v^2/4) := by
  let I := (Set.Ici v).indicator (fun _ : ℝ => (1:ℝ))
  have hi : Measurable I := measurable_const.indicator measurableSet_Ici
  have hi0 : ∀ g : ℝ, 0 ≤ I g := fun g => Set.indicator_nonneg (fun _ _ => zero_le_one) g
  have hi1 : ∀ g : ℝ, ‖I g‖ ≤ (1:ℝ) := by
    intro g
    by_cases hg : g ∈ Set.Ici v <;> simp [I,hg]
  have hIp : MemLp I (ENNReal.ofReal 2) standardReal :=
    MemLp.of_bound hi.aestronglyMeasurable 1 (Filter.Eventually.of_forall hi1)
  have hGp : MemLp (fun g : ℝ => g^2) (ENNReal.ofReal 2) standardReal := by
    have hh := (memLp_id_gaussianReal (μ:=(0:ℝ)) (v:=(1:ℝ≥0)) (4:ℝ≥0)).norm_rpow_div (2:ℝ≥0∞)
    have h₂ : (4:ℝ≥0∞)/2=2 := by
      rw [show (4:ℝ≥0∞)=2*2 by norm_num]
      exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat,id_eq,Real.norm_eq_abs,Real.rpow_two,sq_abs,ENNReal.coe_ofNat,
      h₂,ENNReal.ofReal_ofNat] using hh
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=standardReal)
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun g => sq_nonneg g) (Filter.Eventually.of_forall hi0) hGp hIp
  simp_rw [Real.rpow_two,← Real.sqrt_eq_rpow] at h
  have hEq₁ (g : ℝ) : g^2*I g = (Set.Ici v).indicator (fun z : ℝ => z^2) g := by
    by_cases hg : g ∈ Set.Ici v <;> simp [I,hg]
  have hEq₂ (g : ℝ) : I g^2 = I g := by
    by_cases hg : g ∈ Set.Ici v <;> simp [I,hg]
  simp_rw [hEq₁,hEq₂,← pow_mul] at h
  norm_num at h
  have hI_int : (∫ g, I g ∂standardReal) = standardReal.real (Set.Ici v) := by
    unfold I
    rw [integral_indicator_const (1:ℝ) measurableSet_Ici,smul_eq_mul,mul_one]
  rw [hI_int] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ affineTailConstant_nonneg
  have hb := Real.sqrt_le_sqrt (gaussian_upper_tail_le hv)
  have hx : Real.sqrt (Real.exp (-(v^2)/2))=Real.exp (-v^2/4) := by
    rw [Real.sqrt_eq_rpow,← Real.exp_mul]
    congr 1
    ring
  simpa only [hx,Set.Ici] using hb

end DiffusionLower.Ambiguity.Revised
