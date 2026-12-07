import SqrtDiffusion.Posterior.RealGeometricPosterior
import SqrtDiffusion.Predictor.PosteriorPicardCollision

/-!
# Actual finite Picard injectivity from retained endpoint certificates

This assembly uses only the actual retained starts and the two executed rows at
matching physical nodes. All interior chord covariance bounds and paired-node
secants are proved. The own-start Hellinger, endpoint covariance, and target-time
one-start displacement suppliers remain explicit. No convexity of the retained
set, derivative on initial-state chords, or wide-ellipse claim is made.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Predictor

variable {ι d : Type*} [Fintype d]
variable {s h Λ : ℝ} (N : NodalOperator ι (EuclideanSpace ℝ d) s h Λ)
variable (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]

/-- Direct candidate-map injectivity from actual finite endpoint certificates.
The displacement bound is at `s+τ`, and the strict perturbation margin retains `τ`.
Only rows `j<K` are used to prove any selected row `k≤K`. -/
theorem injOn_posteriorPicard_of_endpoint_certificates
    (hprior : MemLp id 2 prior) {S : Set (EuclideanSpace ℝ d)}
    (K k : ℕ) (hk : k ≤ K) {L η Bτ τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 < τ) (hτh : τ ≤ h)
    (hstartCov : ∀ z ∈ S,
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hnodeCov : ∀ z ∈ S, ∀ j < K, ∀ p,
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (N.node p)
        (N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) j (N.node p)))) ≤ L)
    (hownStart : ∀ z ∈ S, ∀ j < K, ∀ p,
      squaredHellinger (Channel.posterior prior s z)
        (Channel.posterior prior (N.node p)
          (N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) j (N.node p))) ≤ η)
    (hdisplacement : ∀ z ∈ S,
      ‖N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k (s + τ) -
        directEulerCurve s z (Channel.posteriorMean prior s z) (s + τ)‖ ≤ Bτ)
    (hguard : 2 * Real.sqrt η + Real.sqrt (Bτ ^ 2 / (Real.exp τ - 1)) ≤ 1 / 4)
    (hκ : Λ * h * (2 * L) < 1)
    (hq : Λ * τ * (2 * L) * (twoStartFactor Λ h (2 * L) + Real.exp h) < 1) :
    Set.InjOn
      (fun z => N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k (s + τ)) S := by
  have hh : 0 ≤ h := hτ.le.trans hτh
  apply injOn_posteriorPicard_of_collision_pair_secants N prior hprior hh
    (mul_nonneg (by norm_num) hL) K k hk hκ
    (show s + τ ∈ Icc s (s + h) by constructor <;> linarith)
    (by simpa only [add_sub_cancel_left] using hq)
  intro x hx y hy hcollision
  have hstart := posterior_squaredHellinger_le_of_picard_collision prior N k τ hτ x y Bτ
    (hdisplacement x hx) (hdisplacement y hy) hcollision
  have hstartSmall := squaredHellinger_start_le_one_sixteenth_of_guard
    (Channel.posterior prior s x) (Channel.posterior prior s y) hstart hguard
  have hnodeSmall := posterior_picard_pair_squaredHellinger_le_one_sixteenth
    N prior x y K hstart (hownStart x hx) (hownStart y hy) hguard
  constructor
  · exact Posterior.posterior_mean_secant_le_two prior hprior s x y hL
      (hstartCov x hx) (hstartCov y hy) hstartSmall
  · intro j hj p
    exact Posterior.posterior_mean_secant_le_two prior hprior (N.node p)
      (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p))
      (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p))
      hL (hnodeCov x hx j hj p) (hnodeCov y hy j hj p) (hnodeSmall j hj p)

end SqrtDiffusion.Predictor
