import SqrtDiffusion.Simulation.DriftHeatCorrection
import SqrtDiffusion.Simulation.DriftHeatTransport

/-!
# Endpoint-tested heat-chain unbiasedness

This identifies the actual guarded selected-order expectation against the
explicit heat-chain correction. It does not identify an SDE/PDE solution or
assert a pointwise conditional density-ratio formula.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

lemma driftBaseTerm_tested_heat_identity_global (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (Function.uncurry f)) (hf_bound : ∀ t z, ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ)
    (L : ℝ) (hφ_bound : ∀ y, |φ y| ≤ L) :
    Integrable (fun q => φ q.1 * driftCorrectionIntegrand d (ν i) f h x q)
      (driftCorrectionVolume d (ν i)) ∧
    Integrable (fun s => φ (sharedBatch d ν h x F s).1 *
      driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) ∧
    (∫ s, φ (sharedBatch d ν h x F s).1 * driftBaseTerm d ν f h x F s i
      ∂sharedSeedLaw d ν) =
      ∫ q, φ q.1 * driftCorrectionIntegrand d (ν i) f h x q
        ∂driftCorrectionVolume d (ν i) := by
  have htransport := tested_driftOrderEval_transport_global d ν f hh hβ hf hf_bound x F i
    φ hφ L hφ_bound
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d (ν i) =>
      (driftEndpointDensity d (ν i) h x q).toReal *
        (φ q.1 * (driftOrderEval d (ν i) f h x q.1 q.2).1)) =
      (fun q => φ q.1 * driftCorrectionIntegrand d (ν i) f h x q) := by
    funext q
    rw [mul_left_comm, driftEndpointDensity, driftOrderEval_density_mul d (ν i) f hh x q]
  rw [heq] at htransport
  exact htransport

/-- Endpoint-tested unbiasedness of the ACTUAL guarded selected-order statistic.
Both absolute-integrability conclusions are proved, from precisely the Borel and
boundedness assumptions on `[0,h]`. The order may be zero or repeated in the family. -/
theorem driftBaseTerm_tested_heat_identity (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0 : ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ)
    (L : ℝ) (hL : 0 ≤ L) (hφ_bound : ∀ y, |φ y| ≤ L) :
    Integrable (fun q => φ q.1 * driftCorrectionIntegrand d (ν i) f h x q)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure (Fin (ν i) → ℝ)).prod
          (volume : Measure (BridgePoints d (ν i))))) ∧
    Integrable (fun s => φ (sharedBatch d ν h x F s).1 *
      driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) ∧
    (∫ s, φ (sharedBatch d ν h x F s).1 * driftBaseTerm d ν f h x F s i
      ∂sharedSeedLaw d ν) =
      ∫ q, φ q.1 * driftCorrectionIntegrand d (ν i) f h x q
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          ((volume : Measure (Fin (ν i) → ℝ)).prod
            (volume : Measure (BridgePoints d (ν i))))) := by
  have hbounded : ∀ y, |φ y| ≤ max L 0 := by
    simpa only [max_eq_left hL] using hφ_bound
  simpa only [driftCorrectionVolume, driftBaseTerm_zeroExtension,
    driftCorrectionIntegrand_zeroExtension] using
    driftBaseTerm_tested_heat_identity_global d ν (driftZeroExtension d f h) hh hβ
      (measurable_driftZeroExtension d f h hf) (driftZeroExtension_bound f hβ hf_bound)
      x F i φ hφ (max L 0) hbounded

end SqrtDiffusion.Simulation
