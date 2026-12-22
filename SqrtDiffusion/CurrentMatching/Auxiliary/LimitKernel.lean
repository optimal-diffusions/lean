import SqrtDiffusion.CurrentMatching.Auxiliary.BoundedAccuracy

/-! Pointwise TV limits assemble genuine kernels, even when the selected
probability family has no measurability premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Auxiliary
variable {L E : Type*} [MeasurableSpace L] [MeasurableSpace E]

theorem measurable_probabilityFamily_of_tv_limit (P : L → ProbabilityMeasure E)
    (K : ℕ → Kernel L E) [hK : ∀ n,IsMarkovKernel (K n)]
    (hTV : ∀ l,Tendsto (fun n => SqrtDiffusion.totalVariationDistance (P l) (K n l)) atTop (𝓝 0)) :
    Measurable (fun l => (P l : Measure E)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hReal : Measurable (fun l => (P l : Measure E).real A) := by
    apply measurable_of_tendsto_metrizable
      (f:=fun n l => (K n l).real A)
      (fun n => ((K n).measurable_coe hA).ennreal_toReal)
    apply tendsto_pi_nhds.mpr
    intro l
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hTV l)
      (fun _ => norm_nonneg _)
    intro n
    simpa only [Real.norm_eq_abs,abs_sub_comm] using
      SqrtDiffusion.abs_measureReal_sub_le_totalVariationDistance (P l) (K n l) A hA
  have he : (fun l => (P l : Measure E) A)=
      fun l => ENNReal.ofReal ((P l : Measure E).real A) := by
    funext l
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [he]
  exact hReal.ennreal_ofReal

end SqrtDiffusion.CurrentMatching.Auxiliary
