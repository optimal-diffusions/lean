import DiffusionLower.Revision20261203.AmbientMixtureEnergy
import DiffusionLower.Revision20261203.LogUniformEvents
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual log-uniform terminal-event Fubini and ambient mass separation. -/

open MeasureTheory Real Filter Set
open scoped ENNReal Interval

namespace DiffusionLower.Revision20261203

noncomputable def ambientMixtureLaw (K : ℝ → ℝ) (r R b β h : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (ambientMixture K r R b β h x))

theorem ambient_tail_event_integral {a B b : ℝ} {K : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ B) (hKm : Measurable K) (hK : ∀ x, 0 ≤ K x)
    (hKI : ∀ u, Integrable (fun z => K (z-u)))
    (hKM : ∀ u, (∫ z, K (z-u))=1) (S : Set ℝ) :
    Integrable (logUniformTail K a B b) ∧
    IntervalIntegrable (fun u => (∫ z in S, K (z-u)) / u) volume a B ∧
      (∫ z in S, logUniformTail K a B b z) =
        b * ∫ u in a..B, (∫ z in S, K (z-u)) / u := by
  let ν : Measure ℝ := volume.restrict (Ioc a B)
  let μ : Measure ℝ := volume.restrict S
  let F : ℝ × ℝ → ℝ := fun p => K (p.1-p.2) / p.2
  have hFMeas : Measurable F :=
    (hKm.comp (measurable_fst.sub measurable_snd)).div
      measurable_snd
  have hD (u : ℝ) : Integrable (fun z => F (z,u)) :=
    (hKI u).div_const u
  have hU (u : ℝ) : (∫ z, F (z,u)) = u⁻¹ := by
    unfold F
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, hKM, one_mul]
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a B := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_id.inv₀ (fun u hu => (ha.trans_le hu.1).ne')
  have hNorm : (fun u => ∫ z, ‖F (z,u)‖) =ᵐ[ν] (fun u => u⁻¹) := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    apply Eventually.of_forall
    intro u hu
    have hu0 : 0 < u := ha.trans hu.1
    have hp (z : ℝ) : 0 ≤ F (z,u) := div_nonneg (hK _) hu0.le
    simp only [Real.norm_of_nonneg (hp _)]
    exact hU u
  have hFI : Integrable F ((volume : Measure ℝ).prod ν) :=
    (integrable_prod_iff' hFMeas.aestronglyMeasurable).2
      ⟨Eventually.of_forall hD, hInv.1.congr hNorm.symm⟩
  have hFI' : Integrable F (μ.prod ν) :=
    hFI.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hInner (u : ℝ) : (∫ z, F (z,u) ∂μ) = (∫ z in S, K (z-u)) / u := by
    unfold F μ
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const]
  have hInt (z : ℝ) : logUniformTail K a B b z = b * ∫ u, F (z,u) ∂ν := by
    unfold logUniformTail ν F
    rw [intervalIntegral.integral_of_le hab]
  have hFubini : (∫ z, (∫ u, F (z,u) ∂ν) ∂μ) = ∫ u, (∫ z, F (z,u) ∂μ) ∂ν :=
    integral_integral_swap (μ := μ) (ν := ν) (f := fun z u => F (z,u)) hFI'
  refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_, ?_⟩
  · rw [show logUniformTail K a B b = fun z => b*(∫ u, F (z,u) ∂ν) from funext hInt]
    exact hFI.integral_prod_left.const_mul b
  · have h := hFI'.integral_prod_right
    rwa [show (fun u => ∫ z, F (z,u) ∂μ) = _ from funext hInner] at h
  · change (∫ z, logUniformTail K a B b z ∂μ) = _
    simp_rw [hInt]
    rw [integral_const_mul, hFubini]
    simp_rw [hInner]
    rw [intervalIntegral.integral_of_le hab]

theorem ambient_mixture_event_separation {K : ℝ → ℝ} {r R b β h : ℝ}
    (hr : 0 < r) (hrR : r < R) (hb : 0 ≤ b) (hβ0 : 0 < β) (hβ : β ≤ 1/4)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hMass : b*log (R/r)=β)
    (hKm : Measurable K) (hK : ∀ z, 0 ≤ K z)
    (hKI : ∀ u, Integrable (fun z => K (z-u)))
    (hKM : ∀ u, (∫ z, K (z-u))=1)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hBg : (∫ z in S,K z) ≤ β^2)
    (hTail : ∀ u ∈ Icc r R, 1-β^2 ≤ ∫ z in S, K (z-u)) :
    let P := ambientMixtureLaw K r R b β 0
    let Q := ambientMixtureLaw K r R b β h
    0 ≤ P.real S ∧ Q.real S ≤ 3*β ∧ h*β/3 ≤ Q.real S-P.real S := by
  let J := log (R/r)
  let B := ∫ z in S, K z
  let T := (∫ u in r..R, (∫ z in S, K (z-u))/u)/J
  have hJ : 0 < J := log_pos ((lt_div_iff₀ hr).2 (by simpa using hrR))
  obtain ⟨hI,hTI,hEq⟩ :=
    ambient_tail_event_integral (b := b) hr hrR.le hKm hK hKI hKM S
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume r R :=
    ContinuousOn.intervalIntegrable_of_Icc hrR.le
      (continuousOn_id.inv₀ (fun u hu => (hr.trans_le hu.1).ne'))
  have hT0 : 1-β^2 ≤ T := by
    apply (le_div_iff₀ hJ).2
    change (1-β^2)*log (R/r) ≤ _
    rw [← integral_inv_of_pos hr (hr.trans hrR), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hrR.le (hInv.const_mul _) hTI
    intro u hu
    simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hTail u hu) (inv_nonneg.mpr (hr.trans_le hu.1).le)
  have hT1 : T ≤ 1 := by
    apply (div_le_iff₀ hJ).2
    change _ ≤ 1*log (R/r)
    rw [one_mul, ← integral_inv_of_pos hr (hr.trans hrR)]
    apply intervalIntegral.integral_mono_on hrR.le hTI hInv
    intro u hu
    have H := (integral_mono_measure (Measure.restrict_le_self (s := S))
      (Eventually.of_forall (fun z => hK (z-u))) (hKI u)).trans_eq (hKM u)
    simpa only [div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_right H (inv_nonneg.mpr (hr.trans_le hu.1).le)
  have hEq' : (∫ z in S, logUniformTail K r R b z) = β*T := by
    rw [hEq, ← hMass]
    unfold T J
    field_simp [show log (R/r) ≠ 0 from hJ.ne']
  have hBgI : Integrable K := by simpa only [sub_zero] using hKI 0
  have hForm (j : ℝ) (hj : 0 ≤ j) (hj1 : j ≤ 1) :
      (ambientMixtureLaw K r R b β j).real S = eventMixture ((1+j)*β) B T := by
    have hA : 0 ≤ 1-(1+j)*β := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hβ0.le]
    have hB : 0 ≤ 1+j := by positivity
    have hG (x : ℝ) : 0 ≤ ambientMixture K r R b β j x :=
      add_nonneg (mul_nonneg hA (hK x))
        (mul_nonneg hB (logUniformTail_nonneg hr hrR.le hb hK))
    have hGI : Integrable (ambientMixture K r R b β j) :=
      (hBgI.const_mul _).add (hI.const_mul _)
    rw [ambientMixtureLaw, measureReal_def, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hGI.restrict (Eventually.of_forall hG),
      ENNReal.toReal_ofReal (integral_nonneg hG)]
    unfold ambientMixture eventMixture
    rw [integral_add (hBgI.restrict.const_mul _) (hI.restrict.const_mul _),
      integral_const_mul, integral_const_mul, hEq']
    unfold B
    ring
  simp only [hForm 0 le_rfl zero_le_one, add_zero, one_mul, hForm h hh hh1]
  exact ambient_event_mass_gap hβ0.le hβ hh hh1 (integral_nonneg (fun z => hK z)) hBg hT0 hT1

end DiffusionLower.Revision20261203
