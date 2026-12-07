import SqrtDiffusion.Simulation.SharedEndpointLaw
import SqrtDiffusion.Simulation.SharedEndpointTransport

/-! One heat factor multiplying the product of fixed-endpoint conditional densities. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Independent reference measure on all order outputs. -/
def sharedOrdersVolume (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) : Measure (SharedOrders d ν) :=
  Measure.pi fun i => (volume : Measure (Fin (ν i) → ℝ)).prod
    (volume : Measure (BridgePoints d (ν i)))

instance (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) : SigmaFinite (sharedOrdersVolume d ν) := by
  unfold sharedOrdersVolume
  infer_instance

lemma sharedEndpoint_product_density (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun i => randomTimeBridgeLaw d (ν i) h x y) =
      (sharedOrdersVolume d ν).withDensity
        (fun q => ∏ i, randomTimeBridgeDensity d (ν i) h x y (q i)) := by
  let (i : Fin r) : IsProbabilityMeasure (randomTimeBridgeLaw d (ν i) h x y) :=
    isProbabilityMeasure_randomTimeBridgeLaw d (ν i) hh x y
  let (i : Fin r) : SigmaFinite (((volume : Measure (Fin (ν i) → ℝ)).prod
      (volume : Measure (BridgePoints d (ν i)))).withDensity
        (randomTimeBridgeDensity d (ν i) h x y)) :=
    inferInstanceAs (SigmaFinite (randomTimeBridgeLaw d (ν i) h x y))
  exact dependentPi_withDensity
    (fun i => (volume : Measure (Fin (ν i) → ℝ)).prod (volume : Measure (BridgePoints d (ν i))))
    (fun i => randomTimeBridgeDensity d (ν i) h x y)
    (fun i => measurable_randomTimeBridgeDensity d (ν i) h x y)

/-- Exact actual joint density: the endpoint heat factor occurs exactly once. -/
theorem sharedBatch_joint_density (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) :
    (sharedSeedLaw d ν).map (sharedBatch d ν h x F) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (sharedOrdersVolume d ν)).withDensity
        (fun q => ENNReal.ofReal (heatDensity d h (q.1-x)) *
          ∏ i, randomTimeBridgeDensity d (ν i) h x q.1 (q.2 i)) := by
  have he : Measurable (gaussianBridgeEndpoint d h x) :=
    measurable_gaussianBridgeEndpoint d measurable_const measurable_const measurable_id
  have hg : Measurable (fun p : EuclideanSpace ℝ (Fin d) × SharedBlocks d ν =>
      sharedEndpointSection d ν h x p.1 F.2 p.2) :=
    measurable_sharedEndpointSection d ν measurable_const measurable_const measurable_fst
      measurable_const measurable_snd
  have hheat : Measurable (fun y : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (heatDensity d h (y-x))) :=
    ((measurable_heatDensity d).comp
      (measurable_const.prodMk (measurable_id.sub measurable_const))).ennreal_ofReal
  have hdensity : Measurable (fun q : SharedOutput d ν =>
      ∏ i, randomTimeBridgeDensity d (ν i) h x q.1 (q.2 i)) := by
    apply Finset.measurable_prod
    intro i _
    exact ((simplexDensity_measurable (ν i) h).comp
      (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))).mul
      (measurable_bridgeDensity d (ν i) measurable_const measurable_const measurable_fst
        (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))
        (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd))).ennreal_ofReal
  have hp := map_sequential_withDensity (scalarNormalLaw d) (sharedBlocksLaw d ν)
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (sharedOrdersVolume d ν)
    (gaussianBridgeEndpoint d h x) (fun y => sharedEndpointSection d ν h x y F.2)
    (fun y => ENNReal.ofReal (heatDensity d h (y-x)))
    (fun y q => ∏ i, randomTimeBridgeDensity d (ν i) h x y (q i)) he hg hheat hdensity
    (gaussianBridgeEndpoint_density d hh x)
    (fun y => (sharedEndpointSection_law d ν hh x y F.2).trans
      (sharedEndpoint_product_density d ν hh x y))
  calc
    _ = (sharedSeedLaw d ν).map (fun s =>
        (gaussianBridgeEndpoint d h x s.1,
          sharedEndpointSection d ν h x (gaussianBridgeEndpoint d h x s.1) F.2 s.2)) := by
      apply Measure.map_congr
      filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
      rw [sharedBatch_of_valid x F hs, sharedEndpointSection_of_valid x _ F.2 hs]
    _ = _ := hp

/-- Selecting any one order recovers its audited endpoint-averaged heat-chain density. -/
theorem sharedBatch_order_marginal (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) :
    (sharedSeedLaw d ν).map (fun s =>
      ((sharedBatch d ν h x F s).1, (sharedBatch d ν h x F s).2 i)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure (Fin (ν i) → ℝ)).prod
          (volume : Measure (BridgePoints d (ν i))))).withDensity
        (fun q => simplexDensity (ν i) h q.2.1 *
          ENNReal.ofReal (bridgeChainDensity d (ν i) h x q.1 q.2.1 q.2.2)) := by
  have hp := (MeasurePreserving.id (scalarNormalLaw d)).prod
    (measurePreserving_eval (fun j => randomTimeBridgeSeedLaw d (ν j)) i)
  let g : ScalarNormalBlock d × RandomTimeBridgeSeed d (ν i) →
      EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d (ν i) := fun p =>
    (gaussianBridgeEndpoint d h x p.1,
      randomTimeBridge d (ν i) h x (gaussianBridgeEndpoint d h x p.1) (F.2 i) p.2)
  have hg : Measurable g :=
    (measurable_gaussianBridgeEndpoint d measurable_const measurable_const measurable_fst).prodMk
      (measurable_randomTimeBridge d (ν i) measurable_const measurable_const
        (measurable_gaussianBridgeEndpoint d measurable_const measurable_const measurable_fst)
        measurable_const measurable_snd)
  calc
    _ = (sharedSeedLaw d ν).map (g ∘ fun s => (s.1,s.2 i)) := by
      apply Measure.map_congr
      filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
      rw [sharedBatch_of_valid x F hs]
      rfl
    _ = ((scalarNormalLaw d).prod (randomTimeBridgeSeedLaw d (ν i))).map g := by
      rw [← hp.map_eq, Measure.map_map hg hp.measurable]
      rfl
    _ = _ := randomTimeBridge_endpoint_joint_density d (ν i) hh x (F.2 i)


end SqrtDiffusion.Simulation
