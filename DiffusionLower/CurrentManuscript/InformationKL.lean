import DiffusionLower.CurrentManuscript.InformationJoint

/-! Mutual information is the genuine finite joint/product KL, with its actual density. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 500000

theorem channel_information_llr (μ : Measure E) [IsProbabilityMeasure μ] (u : ℝ) :
    llr (jointLaw μ u) ((outputLaw μ u).prod μ)=ᵐ[jointLaw μ u]
      (fun p : E × E => posteriorLogDensity μ u p.1 p.2) := by
  let P := (outputLaw μ u).prod μ
  let f : E × E → ℝ≥0∞ := fun p => ENNReal.ofReal (exp (posteriorLogDensity μ u p.1 p.2))
  have hf : Measurable f := (measurable_information_density μ u).exp.ennreal_ofReal
  have hRN : (jointLaw μ u).rnDeriv P=ᵐ[P] f := by
    rw [channel_joint_eq_withDensity]
    exact Measure.rnDeriv_withDensity P hf
  have hAC : jointLaw μ u ≪ P := channel_joint_absolutelyContinuous μ u
  filter_upwards [hAC.ae_eq hRN] with p hp
  change log (((jointLaw μ u).rnDeriv P p).toReal)=_
  rw [hp,ENNReal.toReal_ofReal (exp_pos _).le,log_exp]

theorem channel_mutual_information_ne_top (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) : channelMutualInformation μ u≠∞ := by
  apply InformationTheory.klDiv_ne_top (channel_joint_absolutelyContinuous μ u)
  exact (integrable_channel_information_density μ hμ u).congr (channel_information_llr μ u).symm

theorem channel_mutual_information_formula (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    (channelMutualInformation μ u).toReal=
      -(Fintype.card ι:ℝ)/2-(∫z,log (normalizer μ u z) ∂outputLaw μ u) := by
  have hI := (integrable_channel_information_density μ hμ u).congr (channel_information_llr μ u).symm
  rw [channelMutualInformation,InformationTheory.toReal_klDiv (channel_joint_absolutelyContinuous μ u) hI]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,add_sub_cancel_right]
  rw [integral_congr_ae (channel_information_llr μ u)]
  exact integral_channel_information_density μ hμ u

theorem channel_information_integral_nonneg (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    0≤-(Fintype.card ι:ℝ)/2-(∫z,log (normalizer μ u z) ∂outputLaw μ u) := by
  rw [← channel_mutual_information_formula μ hμ u]
  exact ENNReal.toReal_nonneg

end DiffusionLower.CurrentManuscript
