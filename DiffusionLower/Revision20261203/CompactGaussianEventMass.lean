import DiffusionLower.Revision20261203.CompactGaussianTailEvents
import DiffusionLower.Revision20261203.LogUniformEvents

/-!
# The actual compact Gaussian pair has the manuscript's event separation

The event is the shared Gaussian half-line used in Lemma 5.2. Its mass in
the continuous component is an explicit average over the compact log-uniform
latent locations. No assumption about terminal probabilities is imposed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval

namespace DiffusionLower.Revision20261203

private theorem compactTranslatedGaussian_event (u : ℝ) (S : Set ℝ) :
    (∫ z in S, compactNormal (z-u)) = (gaussianReal u 1).real S := by
  unfold compactNormal
  rw [measureReal_def]
  simp only [gaussianPDFReal_sub, zero_add]
  rw [gaussianReal_apply_eq_integral u one_ne_zero S, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg_of_ae (Eventually.of_forall (gaussianPDFReal_nonneg _ _))

/-- Restricted Fubini: after smoothing, the continuous tail's event mass is
the exact logarithmic average of the Gaussian event probability along the
latent interval. Integrability of that integrand is also proved. -/
theorem compactTail_event_formula {a B b : ℝ} (ha : 0 < a) (hab : a ≤ B) (S : Set ℝ) :
    IntervalIntegrable (fun u => (gaussianReal u 1).real S / u) volume a B ∧
      (∫ z in S, compactTail a B b z) =
        b * ∫ u in a..B, (gaussianReal u 1).real S / u := by
  let ν : Measure ℝ := volume.restrict (Ioc a B)
  let μ : Measure ℝ := volume.restrict S
  let F : ℝ × ℝ → ℝ := fun p => compactNormal (p.1-p.2) / p.2
  have hFMeas : Measurable F :=
    (compactNormal_continuous.measurable.comp (measurable_fst.sub measurable_snd)).div
      measurable_snd
  have hD (u : ℝ) : Integrable (fun z => F (z,u)) :=
    (compactNormal_translate_integrable u).div_const u
  have hU (u : ℝ) : (∫ z, F (z,u)) = u⁻¹ := by
    unfold F
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, compactNormal_translate_integral, one_mul]
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a B := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_id.inv₀ (fun u hu => (ha.trans_le hu.1).ne')
  have hNorm : (fun u => ∫ z, ‖F (z,u)‖) =ᵐ[ν] (fun u => u⁻¹) := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    apply Eventually.of_forall
    intro u hu
    have hu0 : 0 < u := ha.trans hu.1
    have hp (z : ℝ) : 0 ≤ F (z,u) := div_nonneg (compactNormal_pos _).le hu0.le
    simp only [Real.norm_of_nonneg (hp _)]
    exact hU u
  have hFI : Integrable F ((volume : Measure ℝ).prod ν) :=
    (integrable_prod_iff' hFMeas.aestronglyMeasurable).2
      ⟨Eventually.of_forall hD, hInv.1.congr hNorm.symm⟩
  have hFI' : Integrable F (μ.prod ν) :=
    hFI.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hInner (u : ℝ) : (∫ z, F (z,u) ∂μ) = (gaussianReal u 1).real S / u := by
    unfold F μ
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, compactTranslatedGaussian_event]
  have hInt (z : ℝ) : compactTail a B b z = b * ∫ u, F (z,u) ∂ν := by
    unfold compactTail logUniformTail ν F
    rw [intervalIntegral.integral_of_le hab]
  have hFubini : (∫ z, (∫ u, F (z,u) ∂ν) ∂μ) = ∫ u, (∫ z, F (z,u) ∂μ) ∂ν :=
    integral_integral_swap (μ := μ) (ν := ν) (f := fun z u => F (z,u)) hFI'
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_, ?_⟩
  · have h := hFI'.integral_prod_right
    rwa [show (fun u => ∫ z, F (z,u) ∂μ) = _ from funext hInner] at h
  · change (∫ z, compactTail a B b z ∂μ) = _
    simp_rw [hInt]
    rw [integral_const_mul, hFubini]
    simp_rw [hInner]
    rw [intervalIntegral.integral_of_le hab]

/-- The tail component's actual event probability (before multiplying by
its mixture mass). -/
noncomputable def compactTailEvent (a B : ℝ) (S : Set ℝ) : ℝ :=
  (∫ u in a..B, (gaussianReal u 1).real S / u) / Real.log (B/a)

theorem compactTailEvent_bounds {a B lo : ℝ} (ha : 0 < a) (hab : a < B) (S : Set ℝ)
    (hlo : ∀ u ∈ Icc a B, lo ≤ (gaussianReal u 1).real S) :
    lo ≤ compactTailEvent a B S ∧ compactTailEvent a B S ≤ 1 := by
  have hJ : 0 < Real.log (B/a) := Real.log_pos ((lt_div_iff₀ ha).2 (by simpa using hab))
  have hI := (compactTail_event_formula (b := (1:ℝ)) ha hab.le S).1
  have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a B := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    exact continuousOn_id.inv₀ (fun u hu => (ha.trans_le hu.1).ne')
  unfold compactTailEvent
  constructor
  · apply (le_div_iff₀ hJ).2
    rw [← integral_inv_of_pos ha (ha.trans hab), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab.le (hInv.const_mul lo) hI (fun u hu => by
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hlo u hu) (inv_nonneg.mpr (ha.trans_le hu.1).le))
  · apply (div_le_iff₀ hJ).2
    rw [one_mul, ← integral_inv_of_pos ha (ha.trans hab)]
    exact intervalIntegral.integral_mono_on hab.le hI hInv (fun u hu => by
      have hprob : (gaussianReal u 1).real S ≤ 1 :=
        (measureReal_mono (subset_univ S)).trans_eq probReal_univ
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_right hprob (inv_nonneg.mpr (ha.trans_le hu.1).le))

/-- The precise two compact observed event masses; both keep separate
weights for the atom and the original log-uniform component. -/
theorem compact_observed_event_formula {a B b β h : ℝ}
    (ha : 0 < a) (hab : a < B) (hb : 0 ≤ b) (hβ : b * Real.log (B/a) = β)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hh : 0 ≤ h) {S : Set ℝ} (hS : MeasurableSet S) :
    let p := eventMixture β ((gaussianReal 0 1).real S) (compactTailEvent a B S)
    (compactBaseLaw a B b β).real S = p ∧
      (compactChangedLaw a B b β h).real S =
        (p + h*β*compactTailEvent a B S) / (1+h*β) := by
  obtain ⟨⟨hPI, _⟩, ⟨hQI, _⟩⟩ := compact_pair_normalization ha hab.le hβ hβ0 hh
  have hP (z : ℝ) : 0 ≤ compactBase a B b β z := (compactBase_pos ha hab.le hb hβ1 z).le
  have hQ (z : ℝ) : 0 ≤ compactChanged a B b β h z := by
    rw [compactChanged_ratio ha hab.le hb hβ1]
    have hm := (compactPosterior_bounds ha hab.le hb hβ1 z).1
    exact mul_nonneg (hP z) (div_nonneg (by positivity) (by positivity))
  have hJ : 0 < Real.log (B/a) := Real.log_pos ((lt_div_iff₀ ha).2 (by simpa using hab))
  have hTail : (∫ z in S, compactTail a B b z) = β * compactTailEvent a B S := by
    rw [(compactTail_event_formula ha hab.le S).2, ← hβ]
    unfold compactTailEvent
    field_simp [hJ.ne']
  have hBg : (∫ z in S, compactNormal z) = (gaussianReal 0 1).real S := by
    simpa only [sub_zero] using compactTranslatedGaussian_event 0 S
  have hA := (compactTail_integral (b := b) ha hab.le).1.integrableOn (s := S)
  have hK := compactNormal_integrable.integrableOn (s := S)
  refine ⟨?_, ?_⟩
  · unfold compactBaseLaw
    rw [measureReal_def]
    rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hPI.restrict
      (Eventually.of_forall hP), ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (Eventually.of_forall hP))]
    unfold compactBase eventMixture
    rw [integral_add (hK.const_mul _) hA, integral_const_mul, hTail, hBg]
  · unfold compactChangedLaw
    rw [measureReal_def]
    rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal hQI.restrict
      (Eventually.of_forall hQ), ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (Eventually.of_forall hQ))]
    unfold compactChanged eventMixture
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add (hK.const_mul _) (hA.const_mul _),
      integral_const_mul, integral_const_mul, hTail, hBg]
    ring

/-- Actual terminal event separation for the compact Gaussian pair,
as used in the proof of Lemma 5.2. -/
theorem compact_actual_event_separation {β B b h : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1/4) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hb : 0 ≤ b)
    (hrB : 4 * Real.sqrt (Real.log (1/β)) < B)
    (hMass : b*Real.log (B / (4 * Real.sqrt (Real.log (1/β)))) = β) :
    let r := 4 * Real.sqrt (Real.log (1/β))
    let E := Ici (r/2)
    let p := (compactBaseLaw r B b β).real E
    let q := (compactChangedLaw r B b β h).real E
    0 ≤ p ∧ q ≤ 3*β ∧ h*β/3 ≤ q-p := by
  let r := 4 * Real.sqrt (Real.log (1/β))
  let E := Ici (r/2)
  have hr0 : 0 < r := mul_pos (by norm_num) (Real.sqrt_pos.mpr
    (Real.log_pos ((lt_div_iff₀ hβ).2 (by linarith))))
  have hβlt : β < 1 := by linarith
  have hGauss := compact_gaussian_terminal_events hβ hβlt.le
  obtain ⟨hTail0, hTail1⟩ :=
    compactTailEvent_bounds hr0 hrB E (fun u hu => hGauss.2 u hu.1)
  have hForm := compact_observed_event_formula hr0 hrB hb hMass hβ.le hβlt hh
    (S := E) measurableSet_Ici
  dsimp only at hForm ⊢
  rw [hForm.1, hForm.2]
  exact compact_event_mass_gap hβ.le hβ1 hh hh1 measureReal_nonneg hGauss.1 hTail0 hTail1

end DiffusionLower.Revision20261203
