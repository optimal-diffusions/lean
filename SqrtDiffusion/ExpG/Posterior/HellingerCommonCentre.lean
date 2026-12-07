import SqrtDiffusion.Posterior.HellingerCommonCentre
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Common-center exponential moments from genuine Hellinger proximity
No reverse KL bound is recovered from Hellinger. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {θ : ℝ}
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s u Q L : ℝ} (z x : EuclideanSpace ℝ ι)
variable (hsu : s≤u) (hQ : 0≤Q) (hQ1 : Q≤1/2) (hL : 0≤L)
variable (hc0 : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤L)
variable (hc1 : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x))≤L)
variable (hH : squaredHellinger (Channel.posterior prior s z) (Channel.posterior prior u x)≤Q)

include hsu hQ hQ1 hL hc0 hc1 hH in
/-- The genuine fixed-exponent common-center budget, with no KL premise. -/
theorem common_exp_moment_of_hellinger {D δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 32) (hD : 1≤D) (hδ0 : 0≤δ)
    (h0 : PosteriorExpMoment prior s z (θ) D)
    (h1 : PosteriorExpMoment prior u x (θ) D)
    (hv : Real.exp (u-s)≤2)
    (hδ : ‖channelPosteriorPairDisplacement prior s u z x‖≤δ) :
    Integrable (fun y => Real.exp (((2*θ/5))*channelExpMomentStatistic prior s z y))
      (Channel.posterior prior u x) ∧
    (∫ y, Real.exp (((2*θ/5))*channelExpMomentStatistic prior s z y)
      ∂Channel.posterior prior u x)≤Real.exp (6*D+Q*L+δ^2) := by
  have ht := sharp_common_exp_moment_of_hellinger prior z x hsu hQ hQ1 hL hc0 hc1 hH
    hθ0 (by linarith : 0≤D) h0 h1 hv hδ
  refine ⟨ht.1,ht.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hb := sharpCommonCentre_budget hθ0 hθ1 hQ hQ1 hL hD (by norm_num : (1:ℝ)≤2)
    le_rfl hδ0
  nlinarith

end SqrtDiffusion.RhoJ.ExpG

