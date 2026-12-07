import SqrtDiffusion.Simulation.DriftHeatIdentity
import SqrtDiffusion.Simulation.DriftCoefficientBounds

/-! # Genuine absolute heat-chain integrability and its actual L2 majorant

The positive forward factors and original heat chain are unchanged. Absolute
transport is proved before taking endpoint sections or constructing signed densities.
-/
noncomputable section
namespace SqrtDiffusion.Simulation
open MeasureTheory Set
open scoped ENNReal

/-- Absolute transport for one actual selected order on the original shared seed law. -/
lemma driftBaseTerm_abs_heat_transport_global (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (Function.uncurry f)) (hf_bound : ∀ t z, ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) :
    Integrable (driftCorrectionIntegrand d (ν i) f h x) (driftCorrectionVolume d (ν i)) ∧
    Integrable (fun s => driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) ∧
    (∫ s, |driftBaseTerm d ν f h x F s i| ∂sharedSeedLaw d ν) =
      ∫ q, |driftCorrectionIntegrand d (ν i) f h x q| ∂driftCorrectionVolume d (ν i) := by
  have ht := driftBaseTerm_tested_heat_identity_global d ν f hh hβ hf hf_bound x F i
    (fun _ => 1) measurable_const 1 (fun _ => by norm_num)
  refine ⟨by simpa only [one_mul] using ht.1, by simpa only [one_mul] using ht.2.1, ?_⟩
  let A := fun s : SharedSeed d ν =>
    ((sharedBatch d ν h x F s).1, (sharedBatch d ν h x F s).2 i)
  let G := fun q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d (ν i) =>
    (driftOrderEval d (ν i) f h x q.1 q.2).1
  have hB : Measurable (sharedBatch d ν h x F) := measurable_sharedBatch d ν measurable_const measurable_const
    (measurable_const (a := F)) measurable_id
  have hA : Measurable A := hB.fst.prodMk ((measurable_pi_apply i).comp hB.snd)
  have hG : Measurable G := measurable_driftOrderEval_value d (ν i) f hf
    measurable_const measurable_const measurable_fst measurable_snd
  have hρ := measurable_driftEndpointDensity d (ν i) h x
  have hfin : ∀ᵐ q ∂driftCorrectionVolume d (ν i), driftEndpointDensity d (ν i) h x q < ∞ :=
    Filter.Eventually.of_forall (driftEndpointDensity_lt_top d (ν i) hh x)
  have hmap := sharedBatch_order_marginal d ν hh x F i
  calc
    _ = ∫ s, |G (A s)| ∂sharedSeedLaw d ν := by
      apply integral_congr_ae
      filter_upwards [driftBaseTerm_ae_eq_orderEval d ν f hh x F i] with s hs
      exact congrArg abs hs
    _ = ∫ q, |G q| ∂(sharedSeedLaw d ν).map A :=
      (integral_map hA.aemeasurable (by simpa only [Real.norm_eq_abs] using hG.norm.aestronglyMeasurable)).symm
    _ = ∫ q, |G q| ∂(driftCorrectionVolume d (ν i)).withDensity
        (driftEndpointDensity d (ν i) h x) := by rw [hmap]; rfl
    _ = ∫ q, (driftEndpointDensity d (ν i) h x q).toReal * |G q|
        ∂driftCorrectionVolume d (ν i) :=
      integral_withDensity_eq_integral_toReal_smul hρ hfin _
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (driftOrderEval_density_mul_abs d (ν i) f hh x)

/-- Every true signed heat order is absolutely integrable, with its source L2 coefficient bound.
The singleton family is used only to invoke the existing actual estimator transport. -/
theorem integrable_driftCorrectionIntegrand_bound (d n : ℕ) (f : DriftFunction d)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0:ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0:ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (driftCorrectionIntegrand d n f h x) (driftCorrectionVolume d n) ∧
      (∫ q, |driftCorrectionIntegrand d n f h x q| ∂driftCorrectionVolume d n) ≤
        driftMomentCoefficient n h β 2 := by
  let ν : Fin 1 → ℕ := fun _ => n
  let F : SharedOutput d ν := (0,fun _ => (0,0))
  let i : Fin 1 := 0
  have ht := driftBaseTerm_tested_heat_identity d ν f hh hβ hf hf_bound x F i
    (fun _ => 1) measurable_const 1 (by norm_num) (fun _ => by norm_num)
  have hi : Integrable (driftCorrectionIntegrand d n f h x) (driftCorrectionVolume d n) := by
    simpa only [one_mul,ν,i,driftCorrectionVolume] using ht.1
  refine ⟨hi, ?_⟩
  have he : (∫ s, |driftBaseTerm d ν f h x F s i| ∂sharedSeedLaw d ν) =
      ∫ q, |driftCorrectionIntegrand d n f h x q| ∂driftCorrectionVolume d n := by
    simpa only [driftBaseTerm_zeroExtension,driftCorrectionIntegrand_zeroExtension] using
      (driftBaseTerm_abs_heat_transport_global d ν (driftZeroExtension d f h) hh hβ
        (measurable_driftZeroExtension d f h hf) (driftZeroExtension_bound f hβ hf_bound) x F i).2.2
  rw [← he]
  have hm := driftBaseTerm_memLp_bound d ν f hh hβ (p := 2) (by norm_num) hf hf_bound x F i
  have hmi := hm.1.integrable (by norm_num)
  have hb : ENNReal.ofReal (∫ s, |driftBaseTerm d ν f h x F s i| ∂sharedSeedLaw d ν) ≤
      ENNReal.ofReal (driftMomentCoefficient n h β 2) := by
    calc
      _ = eLpNorm (fun s => driftBaseTerm d ν f h x F s i) 1 (sharedSeedLaw d ν) := by
        rw [eLpNorm_one_eq_lintegral_enorm hmi.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_enorm hmi]
        simp only [Real.norm_eq_abs]
      _ ≤ eLpNorm (fun s => driftBaseTerm d ν f h x F s i) (ENNReal.ofReal 2) (sharedSeedLaw d ν) :=
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
      _ ≤ _ := hm.2
  exact (ENNReal.ofReal_le_ofReal_iff (driftMomentCoefficient_nonneg n hh hβ)).mp hb

end SqrtDiffusion.Simulation
