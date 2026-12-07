import SqrtDiffusion.Simulation.ClippingError
import SqrtDiffusion.Simulation.DriftMoments

open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation

/-- The actual guards are removed only almost everywhere, and the independent
Gaussian coin is pushed to its uniform law; the computed statistic is unchanged. -/
theorem driftAttempt_acceptance_mass_eq (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h : ℝ} (hh : 0 < h)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) :
    ((sharedSeedLaw d ν).prod gaussianCoinLaw)
      {q | (driftAttempt d ν f h x F q).2.1 = true} =
      clippedAcceptedMass (sharedSeedLaw d ν)
        (fun s => (driftBaseEstimator d ν f h x F s).2.2.1) := by
  let U := fun s => (driftBaseEstimator d ν f h x F s).2.2.1
  have hU : Measurable U := measurable_driftBaseEstimator_statistic_restricted d ν f h hf x F
  have hp : MeasurePreserving (fun q : SharedSeed d ν × GaussianCoinSeed =>
      (q.1, gaussianCoin q.2)) ((sharedSeedLaw d ν).prod gaussianCoinLaw)
      ((sharedSeedLaw d ν).prod uniformCoin) :=
    (MeasurePreserving.id (sharedSeedLaw d ν)).prod
      ⟨measurable_gaussianCoin, gaussianCoin_law⟩
  calc
    _ = ((sharedSeedLaw d ν).prod gaussianCoinLaw)
        {q | clippedAccept U (q.1, gaussianCoin q.2) = true} := by
      apply measure_congr
      filter_upwards [driftAttempt_accepted_ae_eq d ν f hh x F] with q hq
      exact congrArg (fun b => b = true) hq
    _ = clippedAttemptLaw (sharedSeedLaw d ν) (acceptanceEvent (clippedAccept U)) := by
      exact hp.measure_preimage
        (measurableSet_acceptanceEvent (clippedAccept U) (measurable_clippedAccept U hU)).nullMeasurableSet
    _ = _ := clippedAcceptance_mass (sharedSeedLaw d ν) U hU

theorem driftAttempt_acceptance_mass_ge_one_third
    (d m : ℕ) (f : DriftFunction d) {h β p : ℝ}
    (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) =>
      f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0 : ℝ) h,
      ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d (manuscriptOrders m))
    (hsmall : (∑ i : Fin m,
      ENNReal.ofReal (simplexNormalizer (i.val + 1) h *
        (β * Real.sqrt (p - 1) / Real.sqrt 2) ^ (i.val + 1))) ≤
      ENNReal.ofReal (1 / 4 : ℝ)) :
    ENNReal.ofReal (1 / 3 : ℝ) ≤
      ((sharedSeedLaw d (manuscriptOrders m)).prod gaussianCoinLaw)
        {q | (driftAttempt d (manuscriptOrders m) f h x F q).2.1 = true} := by
  rw [driftAttempt_acceptance_mass_eq d (manuscriptOrders m) f hh hf x F]
  have hm := integral_driftBaseEstimator_manuscript_eq_one d m f hh hβ hf hf_bound x F
  have hL := driftBaseEstimator_manuscript_centered_memLp_bound d m f hh hβ hp hf hf_bound x F
  exact clippedAcceptedMass_ge_one_third_of_mean_one _ _
    (measurable_driftBaseEstimator_statistic_restricted d (manuscriptOrders m) f h hf x F)
    hm.1 hm.2 hp hL.1 (hL.2.trans hsmall)

end SqrtDiffusion.Simulation
