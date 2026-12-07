import SqrtDiffusion.Diffusion.ReverseDriftRegularity
import SqrtDiffusion.Diffusion.PosteriorLinearGrowth

/-! # Explicit growth of the scheduled-eta reverse drift -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

 theorem reverseDrift_linear_growth {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    {eta : ℝ} (heta : 0 ≤ eta) (U : ℝ) {u : ℝ} (hu : u ≤ U)
    (z : EuclideanSpace ℝ ι) :
    ‖reverseDrift prior eta u z‖ ≤
      (6+7*eta)*(signalGrowthRadius U D+1)*(1+‖z‖) := by
  have hR := (signalGrowthRadius_pos U hD).le
  have hz := norm_nonneg z
  have hg := posteriorMean_linear_growth prior hD hm U hu z
  calc
    _ ≤ ‖(1+eta) • Channel.posteriorMean prior u z‖ + ‖eta • z‖ := norm_sub_le _ _
    _ = (1+eta)*‖Channel.posteriorMean prior u z‖ + eta*‖z‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1+eta), abs_of_nonneg heta]
    _ ≤ (1+eta)*(6*(‖z‖+signalGrowthRadius U D+1))+eta*‖z‖ := by
      gcongr
    _ ≤ _ := by
      nlinarith [mul_nonneg hR hz, mul_nonneg heta hR,
        mul_nonneg heta (mul_nonneg hR hz)]

 theorem reverseDrift_linear_growth_half {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    {eta : ℝ} (heta : 0 ≤ eta) (heta' : eta ≤ 1/2) (U : ℝ) {u : ℝ} (hu : u ≤ U)
    (z : EuclideanSpace ℝ ι) :
    ‖reverseDrift prior eta u z‖ ≤ 10*(signalGrowthRadius U D+1)*(1+‖z‖) := by
  refine (reverseDrift_linear_growth prior hD hm heta U hu z).trans ?_
  have hR := (signalGrowthRadius_pos U hD).le
  gcongr
  linarith

end SqrtDiffusion.Diffusion
