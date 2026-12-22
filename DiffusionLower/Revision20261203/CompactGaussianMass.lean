import DiffusionLower.Revision20261203.CompactGaussianScore
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Normalization of the concrete smoothed compact log-uniform pair

The observed pair is formed from an atom and the same positive compact
log-uniform density used in Lemma 5.2. The positive Gaussian integration
below proves the mass of the continuous tail after smoothing; normalization
is not an extra hypothesis on the observed law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval

namespace DiffusionLower.Revision20261203

theorem compactNormal_translate_integrable (u : ℝ) : Integrable (fun z => compactNormal (z-u)) := by
  simp only [compactNormal, gaussianPDFReal_sub, zero_add]
  exact integrable_gaussianPDFReal u 1

theorem compactNormal_translate_integral (u : ℝ) : (∫ z, compactNormal (z-u)) = 1 := by
  simp only [compactNormal, gaussianPDFReal_sub, zero_add]
  exact integral_gaussianPDFReal_eq_one u one_ne_zero

/-- After Gaussian smoothing, the continuous log-uniform tail still has
mass b log(B/a). The entire integral is a Bochner integral of an integrable
positive density. -/
theorem compactTail_integral {a B b : ℝ} (ha : 0 < a) (hab : a ≤ B) :
    Integrable (compactTail a B b) ∧ (∫ z, compactTail a B b z) = b * Real.log (B / a) := by
  let ν : Measure ℝ := volume.restrict (Ioc a B)
  let F : ℝ × ℝ → ℝ := fun p => compactNormal (p.1-p.2) / p.2
  have hFMeas : Measurable F :=
    (compactNormal_continuous.measurable.comp (measurable_fst.sub measurable_snd)).div
      measurable_snd
  have hD (u : ℝ) : Integrable (fun z => F (z,u)) :=
    (compactNormal_translate_integrable u).div_const u
  have hA (u : ℝ) : (∫ z, F (z,u)) = u⁻¹ := by
    unfold F
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, compactNormal_translate_integral, one_mul]
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a B := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_id.inv₀ (fun u hu => (ha.trans_le hu.1).ne')
  have hInvν : Integrable (fun u : ℝ => u⁻¹) ν := hInv.1
  have hNorm : (fun u => ∫ z, ‖F (z,u)‖) =ᵐ[ν] (fun u => u⁻¹) := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    apply Eventually.of_forall
    intro u hu
    have hu0 : 0 < u := ha.trans hu.1
    have hp (z : ℝ) : 0 ≤ F (z,u) := div_nonneg (compactNormal_pos _).le hu0.le
    simp only [Real.norm_of_nonneg (hp _)]
    exact hA u
  have hFI : Integrable F ((volume : Measure ℝ).prod ν) :=
    (integrable_prod_iff' hFMeas.aestronglyMeasurable).2
      ⟨Eventually.of_forall hD, hInvν.congr hNorm.symm⟩
  have hInt (z : ℝ) : compactTail a B b z = b * ∫ u, F (z,u) ∂ν := by
    unfold compactTail logUniformTail ν F
    rw [intervalIntegral.integral_of_le hab]
  have hFubini : (∫ z, (∫ u, F (z,u) ∂ν)) = ∫ u, (∫ z, F (z,u)) ∂ν :=
    integral_integral_swap (μ := volume) (ν := ν) (f := fun z u => F (z,u)) hFI
  refine ⟨?_, ?_⟩
  · rw [show compactTail a B b = fun z => b * ∫ u, F (z,u) ∂ν from funext hInt]
    exact hFI.integral_prod_left.const_mul b
  · simp_rw [hInt]
    rw [integral_const_mul, hFubini]
    simp_rw [hA]
    change b * (∫ u in Ioc a B, u⁻¹) = _
    rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- Both concrete observed densities integrate to one under the paper's
choice b log(B/a)=β. The score proof did not assume this as an input
about an abstract density. -/
theorem compact_pair_normalization {a B b β h : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hβ : b * Real.log (B / a) = β)
    (hβ0 : 0 ≤ β) (hh : 0 ≤ h) :
    (Integrable (compactBase a B b β) ∧ (∫ z, compactBase a B b β z) = 1) ∧
    (Integrable (compactChanged a B b β h) ∧ (∫ z, compactChanged a B b β h z) = 1) := by
  obtain ⟨hF, hFM⟩ := compactTail_integral (b := b) ha hab
  have hK := compactNormal_integrable.const_mul (1 - β)
  have hCF := hF.const_mul (1 + h)
  have hβh : 1 + h * β ≠ 0 := (show 0 < 1 + h * β by positivity).ne'
  refine ⟨⟨hK.add hF, ?_⟩, ⟨(hK.add hCF).div_const _, ?_⟩⟩
  · unfold compactBase
    rw [integral_add hK hF, integral_const_mul, compactNormal_integral, hFM, hβ]
    ring
  · unfold compactChanged
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add hK hCF, integral_const_mul, integral_const_mul,
      compactNormal_integral, hFM, hβ]
    field_simp
    ring

/-- Probability measures of the two positive observed density formulas. -/
noncomputable def compactBaseLaw (a B b β : ℝ) : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal (compactBase a B b β z))

noncomputable def compactChangedLaw (a B b β h : ℝ) : Measure ℝ :=
  volume.withDensity (fun z => ENNReal.ofReal (compactChanged a B b β h z))

theorem compact_pair_probability {a B b β h : ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hb : 0 ≤ b) (hβ : b * Real.log (B / a) = β)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hh : 0 ≤ h) :
    IsProbabilityMeasure (compactBaseLaw a B b β) ∧
      IsProbabilityMeasure (compactChangedLaw a B b β h) := by
  obtain ⟨⟨hPI, hPM⟩, ⟨hQI, hQM⟩⟩ := compact_pair_normalization ha hab hβ hβ0 hh
  have hP (z : ℝ) : 0 ≤ compactBase a B b β z := (compactBase_pos ha hab hb hβ1 z).le
  have hQ (z : ℝ) : 0 ≤ compactChanged a B b β h z := by
    rw [compactChanged_ratio ha hab hb hβ1]
    have hm := (compactPosterior_bounds ha hab hb hβ1 z).1
    exact mul_nonneg (hP z) (div_nonneg (by positivity) (by positivity))
  constructor
  · refine ⟨?_⟩
    rw [compactBaseLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hPI (Eventually.of_forall hP), hPM,
      ENNReal.ofReal_one]
  · refine ⟨?_⟩
    rw [compactChangedLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hQI (Eventually.of_forall hQ), hQM,
      ENNReal.ofReal_one]

end DiffusionLower.Revision20261203
