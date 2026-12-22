import SqrtDiffusion.Channel.JointPolynomialSmooth
import SqrtDiffusion.Diffusion.PosteriorLinearGrowth

/-! The source joint-smoothness and compact-time growth package for the actual
normalized posterior mean. Its growth constant is derived from the original
prior second moment. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set MeasureTheory
open scoped ENNReal ContDiff
variable {ι : Type*} [Fintype ι]

theorem posteriorMean_uniform_linear_growth_on_Icc
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (a b : ℝ) :
    ∀ u∈Icc a b,∀ z : EuclideanSpace ℝ ι,‖Channel.posteriorMean prior u z‖≤
      (6*(signalGrowthRadius b (∫ x,‖x‖^2 ∂prior)+1))*(1+‖z‖) := by
  let D : ℝ := ∫ x,‖x‖^2 ∂prior
  have hD : 0≤D := integral_nonneg (fun _ => sq_nonneg _)
  have hi : Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖^2) prior :=
    hprior.integrable_norm_pow (by norm_num : (2 : ℕ)≠0)
  have hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D := by
    exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).ge
  intro u hu z
  have h := posteriorMean_linear_growth prior hD hm b hu.2 z
  have hR := (signalGrowthRadius_pos b hD).le
  refine h.trans ?_
  change 6*(‖z‖+signalGrowthRadius b D+1)≤(6*(signalGrowthRadius b D+1))*(1+‖z‖)
  nlinarith [mul_nonneg hR (norm_nonneg z)]

theorem posteriorMean_joint_regular (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (a b : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => Channel.posteriorMean prior p.1 p.2) ∧
    ∃ C : ℝ,0≤C ∧ ∀ u∈Icc a b,∀ z : EuclideanSpace ℝ ι,
      ‖Channel.posteriorMean prior u z‖≤C*(1+‖z‖) := by
  refine ⟨Channel.contDiff_posteriorMean_joint prior,
    6*(signalGrowthRadius b (∫ x,‖x‖^2 ∂prior)+1),?_,posteriorMean_uniform_linear_growth_on_Icc prior hprior a b⟩
  have hD : 0≤∫ x : EuclideanSpace ℝ ι,‖x‖^2 ∂prior := integral_nonneg (fun _ => sq_nonneg _)
  have hR := (signalGrowthRadius_pos b hD).le
  positivity

end SqrtDiffusion.Diffusion
