import SqrtDiffusion.CurrentUpper.PosteriorTypical
import SqrtDiffusion.Posterior.ForwardMoments

/-! Literal `lem:euler`, at every source-good point and arbitrary spatial
perturbation, with one fixed positive triple of absolute constants. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι]

def eulerNeighborhoodTime : ℝ := forwardMomentsTauStar (1/32)
def eulerNeighborhoodExponent : ℝ := forwardMomentsExp (1/32)
def eulerNeighborhoodConstant : ℝ := 16*forwardMomentsConst (1/32)

theorem eulerNeighborhood_constants_pos :
    0<eulerNeighborhoodTime ∧ 0<eulerNeighborhoodExponent ∧ 0<eulerNeighborhoodConstant := by
  exact ⟨forwardMomentsTauStar_pos (by norm_num),forwardMomentsExp_pos (by norm_num),
    mul_pos (by norm_num) (forwardMomentsConst_pos _)⟩

/-- The three source bounds near the Euler line. The two exponential
expectations are genuinely integrable at the actual later posterior. -/
theorem euler_neighborhood (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s : ℝ) (x Δ : EuclideanSpace ℝ ι) {D τ : ℝ} (hD : 0≤D)
    (hgood : SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s x≤Real.exp (16*D))
    (hτ : 0≤τ) (hτmax : τ≤eulerNeighborhoodTime) :
    let y := channelEulerPoint prior s τ x Δ
    Integrable (fun w => Real.exp (eulerNeighborhoodExponent*SqrtDiffusion.Channel.posteriorTheta prior (s+τ) y w))
      (SqrtDiffusion.Channel.posterior prior (s+τ) y) ∧
    (∫ w,Real.exp (eulerNeighborhoodExponent*SqrtDiffusion.Channel.posteriorTheta prior (s+τ) y w)
      ∂SqrtDiffusion.Channel.posterior prior (s+τ) y)≤Real.exp (eulerNeighborhoodConstant*(D+‖Δ‖^2)) ∧
    Integrable (fun w => Real.exp (eulerNeighborhoodExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2))
      (SqrtDiffusion.Channel.posterior prior (s+τ) y) ∧
    (∫ w,Real.exp (eulerNeighborhoodExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2)
      ∂SqrtDiffusion.Channel.posterior prior (s+τ) y)≤Real.exp (eulerNeighborhoodConstant*(D+‖Δ‖^2)) ∧
    ‖SqrtDiffusion.Channel.posteriorMean prior (s+τ) y-Real.exp τ • SqrtDiffusion.Channel.posteriorMean prior s x‖≤
      eulerNeighborhoodConstant*Real.sqrt (D+‖Δ‖^2) := by
  let y := channelEulerPoint prior s τ x Δ
  have hi := SqrtDiffusion.Channel.integrable_posterior_theta_exp prior s x
  have hmoment : PosteriorExpMoment prior s x (1/32) (16*D) := ⟨hi,hgood⟩
  have hf := forwardPosteriorMoments prior s τ x Δ (by norm_num : (0:ℝ)<1/32)
    (by positivity : 0≤16*D) hmoment hτ hτmax
  have hce : 0<eulerNeighborhoodExponent := eulerNeighborhood_constants_pos.2.1
  have hC : 0<forwardMomentsConst (1/32) := forwardMomentsConst_pos _
  have hbudget : forwardMomentsConst (1/32)*(16*D+‖Δ‖^2)≤eulerNeighborhoodConstant*(D+‖Δ‖^2) := by
    unfold eulerNeighborhoodConstant
    nlinarith only [mul_nonneg hC.le (sq_nonneg ‖Δ‖)]
  have hI : Integrable (fun w => Real.exp (eulerNeighborhoodExponent*SqrtDiffusion.Channel.posteriorTheta prior (s+τ) y w))
      (SqrtDiffusion.Channel.posterior prior (s+τ) y) := hf.2.1.1
  have hExp : (∫ w,Real.exp (eulerNeighborhoodExponent*SqrtDiffusion.Channel.posteriorTheta prior (s+τ) y w)
      ∂SqrtDiffusion.Channel.posterior prior (s+τ) y)≤Real.exp (eulerNeighborhoodConstant*(D+‖Δ‖^2)) :=
    hf.2.1.2.trans (Real.exp_le_exp.2 hbudget)
  have hpoint (w : EuclideanSpace ℝ ι) :
      Real.exp (eulerNeighborhoodExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2)≤
      Real.exp (eulerNeighborhoodExponent*SqrtDiffusion.Channel.posteriorTheta prior (s+τ) y w) := by
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ hce.le
    unfold SqrtDiffusion.Channel.posteriorTheta
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hRad : Integrable (fun w => Real.exp (eulerNeighborhoodExponent*‖SqrtDiffusion.Channel.posteriorFluctuation prior (s+τ) y w‖^2))
      (SqrtDiffusion.Channel.posterior prior (s+τ) y) := by
    apply hI.mono' (by unfold SqrtDiffusion.Channel.posteriorFluctuation; fun_prop)
    exact .of_forall fun w => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpoint w
  refine ⟨hI,hExp,hRad,(integral_mono hRad hI hpoint).trans hExp,hf.1.trans ?_⟩
  have hs : Real.sqrt (16*D+‖Δ‖^2)≤4*Real.sqrt (D+‖Δ‖^2) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤D+‖Δ‖^2)]
    nlinarith only [sq_nonneg ‖Δ‖]
  have hh := mul_le_mul_of_nonneg_left hs hC.le
  unfold eulerNeighborhoodConstant
  nlinarith only [hh,mul_nonneg hC.le (Real.sqrt_nonneg (D+‖Δ‖^2))]

end SqrtDiffusion.CurrentUpper
