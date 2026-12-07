import SqrtDiffusion.Simulation.DriftMoments
import SqrtDiffusion.Simulation.SharedEndpointDensity

/-! Endpoint/time/space transport for the actual selected-order statistic. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Endpoint, ordered-time coordinates, and internal-space reference volume. -/
def driftCorrectionVolume (d n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).prod
    ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (BridgePoints d n)))

/-- Actual selected-order density from the established shared-endpoint marginal law. -/
def driftEndpointDensity (d n : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n) : ℝ≥0∞ :=
  simplexDensity n h q.2.1 *
    ENNReal.ofReal (bridgeChainDensity d n h x q.1 q.2.1 q.2.2)

lemma measurable_driftEndpointDensity (d n : ℕ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable (driftEndpointDensity d n h x) := by
  exact ((simplexDensity_measurable n h).comp measurable_snd.fst).mul
    (measurable_bridgeChainDensity d n measurable_const measurable_const measurable_fst
      measurable_snd.fst measurable_snd.snd).ennreal_ofReal

lemma driftEndpointDensity_lt_top (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n) :
    driftEndpointDensity d n h x q < ∞ := by
  have hn : ENNReal.ofReal (simplexNormalizer n h) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (simplexNormalizer_pos n hh))
  unfold driftEndpointDensity simplexDensity
  by_cases hq : q.2.1 ∈ orderedTimes n h
  · rw [indicator_of_mem hq]
    exact ENNReal.mul_lt_top (ENNReal.div_lt_top ENNReal.ofReal_ne_top hn)
      ENNReal.ofReal_lt_top
  · simp [indicator_of_notMem hq]

/-- Removing the full-family guard is justified only almost everywhere under the seed law. -/
lemma driftBaseTerm_ae_eq_orderEval (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν) (i : Fin r) :
    (fun s => driftBaseTerm d ν f h x F s i) =ᵐ[sharedSeedLaw d ν]
      (fun s => (driftOrderEval d (ν i) f h x (sharedBatch d ν h x F s).1
        ((sharedBatch d ν h x F s).2 i)).1) := by
  filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
  rw [driftBaseTerm_eq, ite_eq_left hs]

/-- Bounded endpoint tests preserve the integrability proved in M01. -/
theorem integrable_tested_driftBaseTerm (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0 : ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ)
    (L : ℝ) (hφ_bound : ∀ y, |φ y| ≤ L) :
    Integrable (fun s => φ (sharedBatch d ν h x F s).1 *
      driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) := by
  have hm := driftBaseTerm_memLp_bound d ν f hh hβ (p := 2) (by norm_num)
    hf hf_bound x F i
  have hb : Measurable (sharedBatch d ν h x F) :=
    measurable_sharedBatch d ν measurable_const measurable_const measurable_const measurable_id
  apply (hm.1.integrable (by norm_num)).bdd_mul (c := L)
    (hφ.comp hb.fst).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun s => by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using hφ_bound (sharedBatch d ν h x F s).1

/-- Absolute integrability is transported before any signed integral identity is used.
The density is finite everywhere, so its real-valued weighting is legitimate. -/
lemma tested_driftOrderEval_transport_global (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (Function.uncurry f)) (hf_bound : ∀ t z, ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Measurable φ)
    (L : ℝ) (hφ_bound : ∀ y, |φ y| ≤ L) :
    let W := fun q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d (ν i) =>
      (driftEndpointDensity d (ν i) h x q).toReal *
        (φ q.1 * (driftOrderEval d (ν i) f h x q.1 q.2).1)
    Integrable W (driftCorrectionVolume d (ν i)) ∧
    Integrable (fun s => φ (sharedBatch d ν h x F s).1 *
      driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) ∧
    (∫ s, φ (sharedBatch d ν h x F s).1 * driftBaseTerm d ν f h x F s i
      ∂sharedSeedLaw d ν) = ∫ q, W q ∂driftCorrectionVolume d (ν i) := by
  let A := fun s : SharedSeed d ν =>
    ((sharedBatch d ν h x F s).1, (sharedBatch d ν h x F s).2 i)
  let G := fun q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d (ν i) =>
    φ q.1 * (driftOrderEval d (ν i) f h x q.1 q.2).1
  let μ := driftCorrectionVolume d (ν i)
  let ρ := driftEndpointDensity d (ν i) h x
  have hB : Measurable (sharedBatch d ν h x F) :=
    measurable_sharedBatch d ν measurable_const measurable_const measurable_const measurable_id
  have hA : Measurable A := hB.fst.prodMk ((measurable_pi_apply i).comp hB.snd)
  have hG : Measurable G := (hφ.comp measurable_fst).mul
    (measurable_driftOrderEval_value d (ν i) f hf measurable_const measurable_const
      measurable_fst measurable_snd)
  have hρ : Measurable ρ := measurable_driftEndpointDensity d (ν i) h x
  have hρfinite : ∀ᵐ q ∂μ, ρ q < ∞ :=
    Filter.Eventually.of_forall (driftEndpointDensity_lt_top d (ν i) hh x)
  have hmap : (sharedSeedLaw d ν).map A = μ.withDensity ρ :=
    sharedBatch_order_marginal d ν hh x F i
  have hterm : Integrable (fun s => driftBaseTerm d ν f h x F s i)
      (sharedSeedLaw d ν) :=
    (driftBaseTerm_memLp_bound_global d ν f hh hβ (p := 2) (by norm_num)
      hf hf_bound x F i).1.integrable (by norm_num)
  have hseed : Integrable (fun s => φ (sharedBatch d ν h x F s).1 *
      driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) := by
    apply hterm.bdd_mul (c := L) (hφ.comp hB.fst).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun s => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        hφ_bound (sharedBatch d ν h x F s).1
  have heq : (fun s => φ (sharedBatch d ν h x F s).1 *
      driftBaseTerm d ν f h x F s i) =ᵐ[sharedSeedLaw d ν] G ∘ A := by
    filter_upwards [driftBaseTerm_ae_eq_orderEval d ν f hh x F i] with s hs
    exact congrArg (fun z => φ (sharedBatch d ν h x F s).1 * z) hs
  have hGA : Integrable (G ∘ A) (sharedSeedLaw d ν) := hseed.congr heq
  have hGdensity : Integrable G (μ.withDensity ρ) := by
    rw [← hmap]
    exact (integrable_map_measure hG.aestronglyMeasurable hA.aemeasurable).2 hGA
  have hweighted : Integrable (fun q => (ρ q).toReal * G q) μ :=
    (integrable_withDensity_iff_integrable_smul' hρ hρfinite).1 hGdensity
  refine ⟨hweighted, hseed, ?_⟩
  calc
    _ = ∫ s, G (A s) ∂sharedSeedLaw d ν := integral_congr_ae heq
    _ = ∫ q, G q ∂(sharedSeedLaw d ν).map A :=
      (integral_map hA.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ q, G q ∂μ.withDensity ρ := by rw [hmap]
    _ = ∫ q, (ρ q).toReal * G q ∂μ :=
      integral_withDensity_eq_integral_toReal_smul hρ hρfinite G

end SqrtDiffusion.Simulation
