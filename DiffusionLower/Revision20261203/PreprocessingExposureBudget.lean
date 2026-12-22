import DiffusionLower.Revision20261203.PreprocessingActualExposure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Average prepaid and training exposures, with off-halt states
charged their infinite true cost. This is valid for varying datasets,
seeds, algorithms, and hidden-instance arrays. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S I : Type*} [MeasurableSpace S] [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem exposure_fraction_measurable (seen : S → Finset I)
    (hs : ∀ J, MeasurableSet {s | seen s=J}) :
    Measurable (fun s => ((seen s).card:ℝ)/Fintype.card I) := by
  classical
  have hM : Measurable (fun s => ((seen s).card:ℝ)) := by
    intro E hE
    let J := {i : Finset I | (i.card:ℝ)∈E}
    have h : (fun s => ((seen s).card:ℝ)) ⁻¹' E=⋃ i : J, {s | seen s=i.val} := by
      ext s
      simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
      exact ⟨fun H => ⟨⟨seen s,H⟩,rfl⟩,fun ⟨i,hi⟩ => hi.symm ▸ i.property⟩
    rw [h]
    exact MeasurableSet.iUnion (fun i => hs i.val)
  exact hM.div_const _

theorem exposure_fraction_integrable (μ : Measure S) [IsProbabilityMeasure μ]
    (seen : S → Finset I) (hs : ∀ J, MeasurableSet {s | seen s=J}) :
    Integrable (fun s => ((seen s).card:ℝ)/Fintype.card I) μ := by
  have hc : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›
  apply (integrable_const (1:ℝ)).mono' (exposure_fraction_measurable seen hs).aestronglyMeasurable
  filter_upwards [] with s
  have h0 : 0≤((seen s).card:ℝ)/Fintype.card I := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  exact (div_le_one hc).2 (by exact_mod_cast Finset.card_le_univ (seen s))

theorem average_exposed_share_from_true_offline_budget (μ : Measure S) [IsProbabilityMeasure μ]
    (seen : S → Finset I) (hs : ∀ J, MeasurableSet {s | seen s=J})
    (cost : S → ℝ≥0∞) (hc : Measurable cost) {N : ℕ} {P : ℝ≥0∞}
    (hPoint : ∀ s, ((seen s).card:ℝ≥0∞)≤N+cost s)
    (hPaid : (∫⁻ s, cost s ∂μ)≤P)
    (hSmall : (N:ℝ≥0∞)+P≤(Fintype.card I:ℝ≥0∞)/4) :
    (∫ s, ((seen s).card:ℝ)/Fintype.card I ∂μ)≤1/4 := by
  have hcard : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›
  have hcard' : 0<(Fintype.card I:ℝ≥0∞) := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›
  have hi := exposure_fraction_integrable μ seen hs
  have hC : ∀ s, ENNReal.ofReal (((seen s).card:ℝ)/Fintype.card I) =
      ((seen s).card:ℝ≥0∞)/(Fintype.card I:ℝ≥0∞) := by
    intro s
    rw [ENNReal.ofReal_div_of_pos hcard,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ)≤1/4)).1
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => by positivity))]
  simp_rw [hC]
  calc
    _ ≤ ∫⁻ s, ((N:ℝ≥0∞)+cost s)/(Fintype.card I:ℝ≥0∞) ∂μ :=
      lintegral_mono (fun s => by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (hPoint s) le_rfl)
    _ = ((N:ℝ≥0∞)+(∫⁻ s, cost s ∂μ))/(Fintype.card I:ℝ≥0∞) := by
      simp_rw [div_eq_mul_inv,mul_comm _ ((Fintype.card I:ℝ≥0∞)⁻¹)]
      have hM : Measurable (fun s : S => (N:ℝ≥0∞)+cost s) := measurable_const.add hc
      have hn : Measurable (fun _ : S => (N:ℝ≥0∞)) := measurable_const
      rw [lintegral_const_mul _ hM,lintegral_add_left hn,lintegral_const,
        measure_univ,mul_one]
    _ ≤ (((Fintype.card I:ℝ≥0∞)/4)/(Fintype.card I:ℝ≥0∞)) := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul' ((add_le_add_right hPaid _).trans (by simpa only [div_eq_mul_inv] using hSmall)) le_rfl
    _ = ENNReal.ofReal (1/4:ℝ) := by
      have hFin : (Fintype.card I:ℝ≥0∞)≠∞ := ENNReal.natCast_ne_top _
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_comm _ ((4:ℝ≥0∞)⁻¹),mul_assoc,
        ENNReal.mul_inv_cancel hcard'.ne' hFin,mul_one,← one_div,
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]

end
end DiffusionLower.Revision20261203
