import SqrtDiffusion.Predictor.NovemberCausalExactFlowRegularity
import SqrtDiffusion.Posterior.ForwardMoments

/-! The starting source exponential moment moves to the exact trajectory.
The displacement bound is the P2 case n=0, not a new uniform moment
assumption at every paid time. -/

open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Uniform nearby-posterior source inputs on the physical exact flow. The
first two fields are moments needed for Gaussian localization, and the third
is the dimension-free Frobenius bound used by causal stability. -/
theorem exactElapsed_posterior_tube_of_p2
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 < H) (z : E) {γ τ A B c K F W Ktube : ℝ}
    (p2 : ExactFlowP2 prior (s := s) hD hm hH z γ τ A B)
    (hStart : PicardStartingCaps prior s z c K F W) (hc : 0 < c) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hTime : H ≤ forwardMomentsTauStar c)
    (hTube : forwardMomentsConst c*(K+(H*A)^2) ≤ Ktube) :
    ∀ t ∈ Icc 0 H,
      let y := exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z t
      Integrable (fun w => Real.exp (forwardMomentsExp c*channelComplexTiltStatistic prior (s+t) y w))
        (Channel.posterior prior (s+t) y) ∧
      (∫ w, Real.exp (forwardMomentsExp c*channelComplexTiltStatistic prior (s+t) y w)
        ∂Channel.posterior prior (s+t) y) ≤ Real.exp Ktube ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t) y)) ≤ B := by
  intro t ht
  dsimp only
  let Δ := exactCenteredDisplacement prior (s := s) hD hm hH.le z
  let hsb : s ≤ s+H := le_add_of_nonneg_right hH.le
  let y := exactElapsed prior hD hm hsb z t
  have hE : channelEulerPoint prior s t z (Δ t) = y := by
    unfold Δ exactCenteredDisplacement channelEulerPoint y exactElapsed
    abel
  have hStart' : PosteriorExpMoment prior s z c K := ⟨hStart.eulerInt,hStart.eulerExp⟩
  have hM := (forwardPosteriorMoments prior s t z (Δ t) hc hK hStart' ht.1
    (ht.2.trans hTime)).2.1
  rw [hE] at hM
  have hΔ := (norm_exactCenteredDisplacement_le_of_p2 prior hD hm hH z p2 ht).trans
    (mul_le_mul_of_nonneg_right ht.2 hA)
  have hExp : forwardMomentsConst c*(K+‖Δ t‖^2) ≤ Ktube :=
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hΔ 2))
      (forwardMomentsConst_pos c).le).trans hTube
  have ht' : s+t ∈ Icc s (s+H) := ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 s⟩
  have hF : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t) y)) ≤ B := by
    rw [show y = exactFlow prior hD hm hsb z ⟨s+t,ht'⟩ from forcingExtension_of_mem hsb _ ht']
    exact p2.covariance t ht
  exact ⟨hM.1,hM.2.trans (Real.exp_le_exp.mpr hExp),hF⟩

end SqrtDiffusion.Predictor.NovemberCausal
