import SqrtDiffusion.Diffusion.ForcedReverseIntegral

/-! # Restriction of actual integral solutions, with increments based at the new left endpoint -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E]

 def forcingRestriction {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (w : ForcingPath a b E) : ForcingPath c d E :=
  w.comp ⟨inclusion (Icc_subset_Icc hac hdb), continuous_inclusion _⟩

@[simp] theorem forcingRestriction_apply {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (w : ForcingPath a b E) (t : Icc c d) :
    forcingRestriction hac hdb w t = w ⟨t,hac.trans t.2.1,t.2.2.trans hdb⟩ := rfl

 theorem forcingRestriction_norm_le {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (w : ForcingPath a b E) : ‖forcingRestriction hac hdb w‖ ≤ ‖w‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  exact w.norm_coe_le_norm _

 theorem forcingRestriction_increment {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (hcd : c ≤ d) (w : ForcingPath a b E) (t : Icc c d) :
    forcingIncrement hcd (forcingRestriction hac hdb w) t =
      w ⟨t,hac.trans t.2.1,t.2.2.trans hdb⟩ - w ⟨c,hac,hcd.trans hdb⟩ := by
  rw [forcingIncrement_apply,forcingExtension_of_mem hcd _ t.2,
    forcingExtension_of_mem hcd _ ⟨le_rfl,hcd⟩]
  rfl

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

 theorem forcedDriftIntegrand_restriction {eta a b c d : ℝ} (hab : a ≤ b)
    (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d)
    (z : ForcingPath a b (EuclideanSpace ℝ ι)) {t : ℝ} (ht : t ∈ Icc c d) :
    forcedDriftIntegrand prior eta hcd (forcingRestriction hac hdb z) t =
      forcedDriftIntegrand prior eta hab z t := by
  simp only [forcedDriftIntegrand,forcingExtension_of_mem hcd _ ht,
    forcingExtension_of_mem hab z ⟨hac.trans ht.1,ht.2.trans hdb⟩,forcingRestriction_apply]

 theorem IsForcedReversePath.restriction (hprior : MemLp id 2 prior)
    {eta a b : ℝ} {hab : a ≤ b} {x : EuclideanSpace ℝ ι}
    {w z : ForcingPath a b (EuclideanSpace ℝ ι)}
    (hz : IsForcedReversePath prior eta hab x w z)
    {c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d) :
    IsForcedReversePath prior eta hcd (z ⟨c,hac,hcd.trans hdb⟩)
      (forcingRestriction hac hdb w) (forcingRestriction hac hdb z) := by
  intro t
  have ht : (t:ℝ) ∈ Icc a b := ⟨hac.trans t.2.1,t.2.2.trans hdb⟩
  have hc : c ∈ Icc a b := ⟨hac,hcd.trans hdb⟩
  have hint : (∫ r in c..(t:ℝ), forcedDriftIntegrand prior eta hcd
      (forcingRestriction hac hdb z) r) =
      ∫ r in c..(t:ℝ), forcedDriftIntegrand prior eta hab z r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.2.1] at hr
    exact forcedDriftIntegrand_restriction prior hab hac hdb hcd z ⟨hr.1,hr.2.trans t.2.2⟩
  have hi := forcedDriftIntegrand_continuous prior hprior eta hab z
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) a c) (hi.intervalIntegrable (μ := volume) c (t:ℝ))
  rw [forcingRestriction_apply,forcingRestriction_increment, hint,
    hz ⟨c,hc⟩,hz ⟨t,ht⟩, ← hadd]
  rw [forcingIncrement_apply,forcingIncrement_apply,
    forcingExtension_of_mem hab w ht,forcingExtension_of_mem hab w hc]
  abel

end SqrtDiffusion.Diffusion
