import SqrtDiffusion.Diffusion.ProgressiveAverageAdapted

open MeasureTheory Set
open SqrtDiffusion.Diffusion.ProgressiveAverage
noncomputable section
namespace SqrtDiffusion.November

/-- Actual Lebesgue occupation up to t on the original forward filtration. -/
def progressiveOccupation {Ω : Type*} {a b : ℝ} (f : Icc a b → Ω → ℝ) (t : Icc a b) (ω : Ω) : ℝ :=
  ∫ u in a..(t : ℝ), intervalZero f u ω

theorem isProgressive_occupation {Ω : Type*} [mΩ : MeasurableSpace Ω] {a b : ℝ}
    (ℱ : Filtration (Icc a b) mΩ) (f : Icc a b → Ω → ℝ) (hf : IsProgressive ℱ f) :
    IsProgressive ℱ (progressiveOccupation f) := by
  intro t
  have hprefix := measurable_prefix ℱ f hf t
  let _ : MeasurableSpace Ω := ℱ t
  let Y := fun (p : Iic t × Ω) (u : ℝ) ↦ if a<u ∧ u≤(p.1.val : ℝ) then
    intervalZero (pastCoefficient f t) u p.2 else 0
  have my : Measurable (Function.uncurry Y) := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst.fst))
    · exact (measurable_intervalZero _ hprefix).comp (measurable_snd.prodMk measurable_fst.snd)
    · exact measurable_const
  have h : Measurable (fun p : Iic t × Ω ↦ ∫ u, Y p u) := my.stronglyMeasurable.integral_prod_right.measurable
  convert h using 1
  funext p
  rw [progressiveOccupation,intervalIntegral.integral_of_le p.1.val.2.1]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ Ioc a (p.1.val : ℝ)
  · rw [indicator_of_mem hu]
    change a<u ∧ u≤(p.1.val : ℝ) at hu
    simp only [Y,hu]
    exact (intervalZero_prefix f t (hu.2.trans p.1.2) p.2).symm
  · rw [indicator_of_notMem hu]
    change ¬(a<u ∧ u≤(p.1.val : ℝ)) at hu
    simp only [Y,hu,ite_false]

end SqrtDiffusion.November
