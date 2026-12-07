import DiffusionLower.Dense.Embedding
import DiffusionLower.Smoothness.SmoothClass

/-! The generic support and smoothness consequences of zero padding, without
any dependencies on the legacy hard-input constructions. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace DiffusionLower.RevisedPadding
noncomputable section

open DiffusionLower.Dense (padding projection localVariance localPoint embeddedField)

/-- A probability law supported in a closed ball has an actual singleton
external cover. The radius is the closed-cover radius, including its boundary. -/
theorem externalCoveringNumber_support_eq_one {d : ℕ} (ν : Measure (Euc d))
    [IsProbabilityMeasure ν] {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ᵐ x ∂ν, ‖x‖ ≤ R) :
    Metric.externalCoveringNumber (Real.toNNReal R) ν.support = (1 : ℕ) := by
  have hsupport : ν.support ⊆ Metric.closedBall 0 R :=
    Measure.support_subset_of_isClosed Metric.isClosed_closedBall (by
      change ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R
      simpa only [Metric.mem_closedBall, dist_zero_right] using hbound)
  have hcover : Metric.IsCover (Real.toNNReal R) ν.support ({0} : Set (Euc d)) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    simpa only [Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left,
      Real.coe_toNNReal R hR] using hsupport
  apply le_antisymm
  · simpa only [Set.encard_singleton, Nat.cast_one] using hcover.externalCoveringNumber_le_encard
  · exact Order.one_le_iff_pos.mpr
      (Metric.externalCoveringNumber_pos_iff.mpr (Measure.nonempty_support
        (IsProbabilityMeasure.ne_zero ν)))

/-- Actual norm containment proves both model promises directly. In particular,
the second moment is bounded as a nonnegative integral before any real coercion. -/
theorem isAdmissiblePrior_of_ae_norm_le {d : ℕ} {D δ R : ℝ}
    (ν : Measure (Euc d)) [IsProbabilityMeasure ν]
    (hδ : 0 < δ) (hD : 1 ≤ D) (hR : 0 < R)
    (hbound : ∀ᵐ x ∂ν, ‖x‖ ≤ R)
    (hmoment : R^2 ≤ (d : ℝ)) (hcost : R^2/δ ≤ D) :
    IsAdmissiblePrior d D δ ν where
  isProbability := inferInstance
  second_moment := by
    calc
      (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂ν) ≤ ∫⁻ _, ENNReal.ofReal (R^2) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hbound] with x hx
        exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg x) hR.le).mpr hx)
      _ = ENNReal.ofReal (R^2) := by simp
      _ ≤ ENNReal.ofReal (d : ℝ) := ENNReal.ofReal_le_ofReal hmoment
      _ = (d : ℝ≥0∞) := by simp
  intrinsic := by
    have hc := SqrtDiffusion.Channel.intrinsicDimension_le_cover_cost (d := d) δ hδ
      (Real.toNNReal R) (Real.toNNReal_pos.mpr hR) ν.support
      (externalCoveringNumber_support_eq_one ν hR.le hbound) (le_refl 1)
    simp only [Nat.cast_one, Real.log_one, zero_add, Real.coe_toNNReal R hR.le] at hc
    exact hc.trans (max_le hD hcost)

theorem contDiffAt_embeddedField {m d : ℕ} (hmd : m ≤ d) {lambda : ℝ} (hlam : 0 < lambda)
    {s : Field m} (hs : ContDiffOn ℝ ∞ (fun q : ℝ × Euc m => s q.1 q.2) (positiveTime m))
    {q : ℝ × Euc d} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => embeddedField hmd lambda s p.1 p.2) q := by
  have hlam2 : (0 : ℝ) < lambda ^ 2 := by positivity
  have hproj : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d => projection hmd p.2) q :=
    (((projection hmd).contDiff).contDiffAt).comp q contDiffAt_snd
  have hpad : ContDiff ℝ ∞ (fun y : Euc m => padding hmd y) :=
    (padding hmd).toContinuousLinearMap.contDiff
  have hsloc : ContDiffAt ℝ ∞
      (fun p : ℝ × Euc d => s (p.1 / lambda ^ 2) (lambda⁻¹ • projection hmd p.2)) q := by
    have hmap : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d =>
        ((p.1 / lambda ^ 2, lambda⁻¹ • projection hmd p.2) : ℝ × Euc m)) q :=
      (contDiffAt_fst.div_const _).prodMk (hproj.const_smul lambda⁻¹)
    have hat : ContDiffAt ℝ ∞ (fun r : ℝ × Euc m => s r.1 r.2)
        ((q.1 / lambda ^ 2, lambda⁻¹ • projection hmd q.2) : ℝ × Euc m) :=
      hs.contDiffAt ((isOpen_positiveTime m).mem_nhds
        (show (0 : ℝ) < q.1 / lambda ^ 2 by positivity))
    exact hat.comp q hmap
  have hfirst : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d =>
      lambda⁻¹ • padding hmd (s (p.1 / lambda ^ 2) (lambda⁻¹ • projection hmd p.2))) q :=
    ((hpad.contDiffAt).comp q hsloc).const_smul lambda⁻¹
  have hsecond : ContDiffAt ℝ ∞ (fun p : ℝ × Euc d =>
      p.1⁻¹ • (p.2 - padding hmd (projection hmd p.2))) q :=
    (contDiffAt_fst.inv hq.ne').smul
      (contDiffAt_snd.sub ((hpad.contDiffAt).comp q hproj))
  refine (hfirst.sub hsecond).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_positiveTime d).mem_nhds hq] with p hp
  have hp' : (0 : ℝ) < p.1 := hp
  rw [embeddedField, ite_eq_left hp', localVariance, localPoint]

theorem isSmoothField_embeddedField {m d : ℕ} (hmd : m ≤ d) {lambda : ℝ}
    (hlam : 0 < lambda) {s : Field m}
    (hs : ContDiffOn ℝ ∞ (fun q : ℝ × Euc m => s q.1 q.2) (positiveTime m)) :
    IsSmoothField d (embeddedField hmd lambda s) :=
  fun _q hq => (contDiffAt_embeddedField hmd hlam hs hq).contDiffWithinAt

end
end DiffusionLower.RevisedPadding
