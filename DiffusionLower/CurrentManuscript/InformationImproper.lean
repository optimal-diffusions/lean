import DiffusionLower.CurrentManuscript.InformationCapacity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The negative-infinite information endpoint gives the genuine improper trace identity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 500000

theorem channel_information_eq_improper_trace (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    IntegrableOn (averagedCovarianceTrace μ) (Iic u) volume ∧
      (channelMutualInformation μ u).toReal=∫v in Iic u,averagedCovarianceTrace μ v := by
  have hCont := continuous_averagedCovarianceTrace μ
  have hLim : Tendsto (fun a : ℝ => ∫v in a..u,‖averagedCovarianceTrace μ v‖)
      atBot (𝓝 (channelMutualInformation μ u).toReal) := by
    simp_rw [Real.norm_of_nonneg (averagedCovarianceTrace_nonneg μ _),
      ← channel_mutual_information_increment μ hμ]
    have hh := (tendsto_const_nhds (x:=(channelMutualInformation μ u).toReal)).sub
      (tendsto_channel_information_atBot μ hμ)
    simpa only [sub_zero] using hh
  have hInt : IntegrableOn (averagedCovarianceTrace μ) (Iic u) volume :=
    integrableOn_Iic_of_intervalIntegral_norm_tendsto (channelMutualInformation μ u).toReal u
      (fun a : ℝ => (hCont.intervalIntegrable a u).1) tendsto_id hLim
  refine ⟨hInt,?_⟩
  have hh := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun v _ => hasDerivAt_channel_mutual_information μ hμ v) hInt
    (tendsto_channel_information_atBot μ hμ)
  simpa only [sub_zero] using hh.symm

end DiffusionLower.CurrentManuscript
