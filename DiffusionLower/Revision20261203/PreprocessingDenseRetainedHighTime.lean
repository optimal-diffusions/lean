import DiffusionLower.Revision20261203.PreprocessingDenseBookEnergy
import DiffusionLower.Revision20261203.PreprocessingLabeledTrueDirichlet
import DiffusionLower.Revision20261203.PreprocessingRatioEnergy

/-! The full retained dense book in Remark 3.8 has the genuine two
claimed large-time estimates, under the same retention event used
to charge its visibility. There is no extra L² input assumption. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m M : ℕ}

theorem denseBookHighEnergy_eq_nativeRatioEnergy (hm : 0 < m)
    (C : Dense.Revised.Book m M) (β : ℝ) {T : ℝ} (hT : 0 < T) :
    denseBookHighEnergy T β C =
      nativeRatioEnergy (Cloud.Revised.reference m) (Dense.Revised.prior C β) T := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  unfold denseBookHighEnergy nativeRatioEnergy
  apply lintegral_congr
  intro x
  have hg := Dense.PhysicalChannel.smoothedDensity_pos (Cloud.Revised.reference m) hT x
  change ENNReal.ofReal _ = ENNReal.ofReal (smoothedDensity (Cloud.Revised.reference m) T x) *
    ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul hg.le]
  congr 1
  unfold nativeDensityRatio
  field_simp [hg.ne']

theorem retained_dense_book_H_D_high_time (hm : 0 < m) (hM : 1 ≤ M)
    {β : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1)
    (C : Dense.Revised.Book m M) {T t : ℝ} (hT : 0 < T) (ht : 2*T ≤ t)
    {E : ℝ≥0∞} (hE : E ≠ ∞) (hRetained : denseBookHighEnergy T β C ≤ E) :
    nativeRatioEnergy (Cloud.Revised.reference m) (Dense.Revised.prior C β) t ≤ E ∧
    ENNReal.ofReal t *
      nativeDiffuseDirichlet (Cloud.Revised.reference m) (Dense.Revised.prior C β) t ≤ 2*E := by
  let μ := Cloud.Revised.reference m
  let ν := Dense.Revised.prior C β
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let _ := Dense.Revised.isProbabilityMeasure_prior hm hM C hb hb1
  have hB : nativeRatioEnergy μ ν T ≤ E :=
    (denseBookHighEnergy_eq_nativeRatioEnergy hm C β hT).symm.le.trans hRetained
  have hM' := finite_ratio_energy_memLp μ ν hT (ne_top_of_le_ne_top hE hB)
  have ht' : T < t := lt_of_lt_of_le (by linarith) ht
  constructor
  · have hR := nativeRatioEnergy_contraction μ ν hT (sub_pos.2 ht') hM'
    rw [show T+(t-T)=t by ring] at hR
    exact hR.trans hB
  · have hYn : MemLp id 2 ν := MemLp.of_bound (by fun_prop) _ (Dense.Revised.ae_norm_prior_le C β)
    have hD := true_labeled_reference_highTime_dirichlet hm ν hT ht
      (native_gaussian_smoothing_preserves_second_moment μ (Cloud.Revised.memLp_reference hm) T)
      (native_gaussian_smoothing_preserves_second_moment ν hYn T) hM'
    exact hD.trans (mul_le_mul' le_rfl hB)

end
end DiffusionLower.Revision20261203
