import SqrtDiffusion.Predictor.EndpointChordInjectivity
import SqrtDiffusion.Predictor.PicardContractionLog

/-!
# Actual fine and coarse candidate injectivity

The real nodal operator bounds are discharged by their accepted logarithmic
bounds. The actual direct maps, actual node times, recomputed caches and finite
row ranges remain visible in every supplier hypothesis.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Predictor
variable {d : Type*} [Fintype d]
variable (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]

/-- Actual direct fine map, with its logarithmic operator estimate proved. -/
theorem injOn_directFinePicard_of_endpoint_certificates
    (hprior : MemLp id 2 prior) {M : ℕ} (hM : 0 < M) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {S : Set (EuclideanSpace ℝ d)} (K k : ℕ) (hk : k ≤ K) {L η Bτ τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 < τ) (hτh : τ ≤ h)
    (hstartCov : ∀ z ∈ S,
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hnodeCov : ∀ z ∈ S, ∀ j < K, ∀ p : Fin (M + 1),
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior
        (directFineNode (by omega : 2 ≤ M + 1) s h p)
        (directFinePicard (by omega : 2 ≤ M + 1) s h z
          (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) j
          (directFineNode (by omega : 2 ≤ M + 1) s h p)))) ≤ L)
    (hownStart : ∀ z ∈ S, ∀ j < K, ∀ p : Fin (M + 1),
      squaredHellinger (Channel.posterior prior s z)
        (Channel.posterior prior (directFineNode (by omega : 2 ≤ M + 1) s h p)
          (directFinePicard (by omega : 2 ≤ M + 1) s h z
            (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) j
            (directFineNode (by omega : 2 ≤ M + 1) s h p))) ≤ η)
    (hdisplacement : ∀ z ∈ S,
      ‖directFinePicard (by omega : 2 ≤ M + 1) s h z
          (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k (s + τ) -
        directEulerCurve s z (Channel.posteriorMean prior s z) (s + τ)‖ ≤ Bτ)
    (hguard : 2 * Real.sqrt η + Real.sqrt (Bτ ^ 2 / (Real.exp τ - 1)) ≤ 1 / 4)
    (hκ : lebesgueLog M * h * (2 * L) < 1)
    (hq : lebesgueLog M * τ * (2 * L) *
      (twoStartFactor (lebesgueLog M) h (2 * L) + Real.exp h) < 1) :
    Set.InjOn
      (fun z => directFinePicard (by omega : 2 ≤ M + 1) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k (s + τ)) S := by
  let N := directFineNodalOperator (EuclideanSpace ℝ d) (by omega : 2 ≤ M + 1)
    s hh (lebesgueLog M) (lebesgueLog_nonneg M) (directFine_nodal_bound_log hM s hh)
  have hpicard (z : EuclideanSpace ℝ d) :
      N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) =
      directFinePicard (by omega : 2 ≤ M + 1) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) :=
    directFineNodalOperator_picard _ s hh _ _ z _ _
  have hnode (p : Fin (M + 1)) : N.node p = directFineNode (by omega : 2 ≤ M + 1) s h p := rfl
  have hinj := injOn_posteriorPicard_of_endpoint_certificates N prior hprior K k hk hL hτ hτh
    hstartCov (by simpa only [hpicard, hnode] using hnodeCov)
    (by simpa only [hpicard, hnode] using hownStart)
    (by simpa only [hpicard] using hdisplacement) hguard hκ hq
  simpa only [hpicard] using hinj

/-- Actual direct coarse map, with its logarithmic operator estimate proved. -/
theorem injOn_directCoarsePicard_of_endpoint_certificates
    (hprior : MemLp id 2 prior) {M : ℕ} (hM : 0 < M) (s : ℝ) {h : ℝ} (hh : 0 < h)
    {S : Set (EuclideanSpace ℝ d)} (K k : ℕ) (hk : k ≤ K) {L η Bτ τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 < τ) (hτh : τ ≤ h)
    (hstartCov : ∀ z ∈ S,
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hnodeCov : ∀ z ∈ S, ∀ j < K, ∀ p : (Fin (M + 1) × Fin (M + 1)),
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior
        (directCoarseNode (by omega : 2 ≤ M + 1) s h p)
        (directCoarsePicard (by omega : 2 ≤ M + 1) s h z
          (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) j
          (directCoarseNode (by omega : 2 ≤ M + 1) s h p)))) ≤ L)
    (hownStart : ∀ z ∈ S, ∀ j < K, ∀ p : (Fin (M + 1) × Fin (M + 1)),
      squaredHellinger (Channel.posterior prior s z)
        (Channel.posterior prior (directCoarseNode (by omega : 2 ≤ M + 1) s h p)
          (directCoarsePicard (by omega : 2 ≤ M + 1) s h z
            (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) j
            (directCoarseNode (by omega : 2 ≤ M + 1) s h p))) ≤ η)
    (hdisplacement : ∀ z ∈ S,
      ‖directCoarsePicard (by omega : 2 ≤ M + 1) s h z
          (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k (s + τ) -
        directEulerCurve s z (Channel.posteriorMean prior s z) (s + τ)‖ ≤ Bτ)
    (hguard : 2 * Real.sqrt η + Real.sqrt (Bτ ^ 2 / (Real.exp τ - 1)) ≤ 1 / 4)
    (hκ : lebesgueLog M * h * (2 * L) < 1)
    (hq : lebesgueLog M * τ * (2 * L) *
      (twoStartFactor (lebesgueLog M) h (2 * L) + Real.exp h) < 1) :
    Set.InjOn
      (fun z => directCoarsePicard (by omega : 2 ≤ M + 1) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k (s + τ)) S := by
  let N := directCoarseNodalOperator (EuclideanSpace ℝ d) (by omega : 2 ≤ M + 1)
    s hh (lebesgueLog M) (lebesgueLog_nonneg M) (directCoarse_nodal_bound_log hM s hh)
  have hpicard (z : EuclideanSpace ℝ d) :
      N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) =
      directCoarsePicard (by omega : 2 ≤ M + 1) s h z
        (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) :=
    directCoarseNodalOperator_picard _ s hh _ _ z _ _
  have hnode (p : (Fin (M + 1) × Fin (M + 1))) : N.node p = directCoarseNode (by omega : 2 ≤ M + 1) s h p := rfl
  have hinj := injOn_posteriorPicard_of_endpoint_certificates N prior hprior K k hk hL hτ hτh
    hstartCov (by simpa only [hpicard, hnode] using hnodeCov)
    (by simpa only [hpicard, hnode] using hownStart)
    (by simpa only [hpicard] using hdisplacement) hguard hκ hq
  simpa only [hpicard] using hinj

end SqrtDiffusion.Predictor
