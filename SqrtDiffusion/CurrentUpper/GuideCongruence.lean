import SqrtDiffusion.CurrentUpper.GuideVelocity

/-! Changing an AE velocity representative preserves every reference mean
and path pointwise. This allows the source witness to retain a Borel bound. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Simulation.OneCoin SqrtDiffusion.Corrector.November

theorem boundedGuideMean_congr_ae {d : ℕ} (eta : ℝ) (z cache : E d)
    {v v' : ℝ → E d} (he : v=ᵐ[volume] v') :
    boundedGuideMean eta z cache v=boundedGuideMean eta z cache v' := by
  have hd : guideDisplacement cache v=guideDisplacement cache v' := by
    funext t
    unfold guideDisplacement
    congr 1
    exact intervalIntegral.integral_congr_ae (he.mono (fun _ h _ => h))
  unfold boundedGuideMean
  rw [hd]

theorem boundedGuidePath_congr_ae {d : ℕ} (h eta : ℝ) (z cache : E d)
    {v v' : ℝ → E d} (hi : Integrable v volume) (hi' : Integrable v' volume)
    (he : v=ᵐ[volume] v') :
    boundedGuidePath h eta z cache v hi=boundedGuidePath h eta z cache v' hi' := by
  apply ContinuousMap.ext
  intro t
  exact congrFun (boundedGuideMean_congr_ae eta z cache he) t

end SqrtDiffusion.CurrentUpper
