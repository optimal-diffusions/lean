import SqrtDiffusion.Simulation.SharedEndpointGeometry

/-!
# Exact finite shared-endpoint laws

Order independence is proved for every fixed endpoint. Mixing over the one
actual endpoint uses precisely one heat law. No unconditional cross-order
bridge or increment independence is asserted.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Every fixed endpoint has the actual conditional product law. -/
theorem sharedEndpointSection_law (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) (F : SharedOrders d ν) :
    (sharedBlocksLaw d ν).map (sharedEndpointSection d ν h x y F) =
      Measure.pi (fun i => randomTimeBridgeLaw d (ν i) h x y) := by
  let (i : Fin r) : IsProbabilityMeasure (randomTimeBridgeLaw d (ν i) h x y) :=
    isProbabilityMeasure_randomTimeBridgeLaw d (ν i) hh x y
  have hp := measurePreserving_pi (fun i => randomTimeBridgeSeedLaw d (ν i))
    (fun i => randomTimeBridgeLaw d (ν i) h x y) (fun i =>
      (show MeasurePreserving (randomTimeBridge d (ν i) h x y (F i))
        (randomTimeBridgeSeedLaw d (ν i)) (randomTimeBridgeLaw d (ν i) h x y) from
        ⟨measurable_randomTimeBridge d (ν i) measurable_const measurable_const
          measurable_const measurable_const measurable_id,
          randomTimeBridge_joint_density d (ν i) hh x y (F i)⟩))
  calc
    _ = (sharedBlocksLaw d ν).map
        (fun b i => randomTimeBridge d (ν i) h x y (F i) (b i)) := by
      apply Measure.map_congr
      filter_upwards [sharedValid_ae d ν hh] with b hb
      exact sharedEndpointSection_of_valid x y F hb
    _ = _ := hp.map_eq

/-- Independence is derived from the exact map law, with the full guard retained. -/
theorem sharedEndpointSection_iIndepFun (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x y : EuclideanSpace ℝ (Fin d)) (F : SharedOrders d ν) :
    iIndepFun (fun i b => sharedEndpointSection d ν h x y F b i) (sharedBlocksLaw d ν) := by
  have hm : Measurable (sharedEndpointSection d ν h x y F) :=
    measurable_sharedEndpointSection d ν measurable_const measurable_const
      measurable_const measurable_const measurable_id
  have hs := sharedEndpointSection_law d ν hh x y F
  let (i : Fin r) : IsProbabilityMeasure (randomTimeBridgeLaw d (ν i) h x y) :=
    isProbabilityMeasure_randomTimeBridgeLaw d (ν i) hh x y
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((measurable_pi_apply i).comp hm).aemeasurable)).2
  change (sharedBlocksLaw d ν).map (sharedEndpointSection d ν h x y F) = _
  rw [hs]
  congr 1
  funext i
  rw [← Measure.map_map (measurable_pi_apply i) hm, hs]
  exact (measurePreserving_eval (fun i => randomTimeBridgeLaw d (ν i) h x y) i).map_eq.symm

/-- The unconditional law is a mixture over one heat-density endpoint. -/
theorem sharedBatch_lintegral (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν)
    (Φ : SharedOutput d ν → ℝ≥0∞) (hΦ : Measurable Φ) :
    (∫⁻ s, Φ (sharedBatch d ν h x F s) ∂sharedSeedLaw d ν) =
      ∫⁻ y, ∫⁻ q, Φ (y,q) ∂(Measure.pi fun i => randomTimeBridgeLaw d (ν i) h x y)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun y => ENNReal.ofReal (heatDensity d h (y-x)))) := by
  let G : EuclideanSpace ℝ (Fin d) → SharedBlocks d ν → SharedOutput d ν :=
    fun y b => (y, sharedEndpointSection d ν h x y F.2 b)
  have hG : Measurable (Function.uncurry G) :=
    measurable_fst.prodMk (measurable_sharedEndpointSection d ν measurable_const
      measurable_const measurable_fst measurable_const measurable_snd)
  have he : MeasurePreserving (gaussianBridgeEndpoint d h x) (scalarNormalLaw d)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y => ENNReal.ofReal (heatDensity d h (y-x)))) :=
    ⟨measurable_gaussianBridgeEndpoint d measurable_const measurable_const measurable_id,
      gaussianBridgeEndpoint_density d hh x⟩
  have hsec (y : EuclideanSpace ℝ (Fin d)) :
      (∫⁻ b, Φ (G y b) ∂sharedBlocksLaw d ν) =
        ∫⁻ q, Φ (y,q) ∂(Measure.pi fun i => randomTimeBridgeLaw d (ν i) h x y) := by
    rw [← sharedEndpointSection_law d ν hh x y F.2]
    exact (lintegral_map (show Measurable (fun q : SharedOrders d ν => Φ (y,q)) from
      hΦ.comp (measurable_const.prodMk measurable_id))
      (show Measurable (sharedEndpointSection d ν h x y F.2) from
        measurable_sharedEndpointSection d ν measurable_const measurable_const
          measurable_const measurable_const measurable_id)).symm
  calc
    _ = ∫⁻ s, Φ (G (gaussianBridgeEndpoint d h x s.1) s.2) ∂sharedSeedLaw d ν := by
      apply lintegral_congr_ae
      filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
      rw [sharedBatch_of_valid x F hs]
      simp only [G, sharedEndpointSection_of_valid x _ F.2 hs]
    _ = ∫⁻ e, ∫⁻ b, Φ (G (gaussianBridgeEndpoint d h x e) b)
        ∂sharedBlocksLaw d ν ∂scalarNormalLaw d := by
      exact lintegral_prod _ ((hΦ.comp (hG.comp
        ((he.measurable.comp measurable_fst).prodMk measurable_snd))).aemeasurable)
    _ = ∫⁻ y, ∫⁻ b, Φ (G y b) ∂sharedBlocksLaw d ν
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun y => ENNReal.ofReal (heatDensity d h (y-x)))) := by
      exact he.lintegral_comp ((show Measurable (Function.uncurry (fun y b => Φ (G y b)))
        from hΦ.comp hG).lintegral_prod_right)
    _ = _ := lintegral_congr hsec

/-- The independent coordinate time samplers' entire family law. -/
lemma sharedRawTimes_preserving (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (F : SharedOrders d ν) :
    MeasurePreserving
      (fun b : SharedBlocks d ν => fun i =>
        gaussianTimeArray (ν i) h (F i).1 (gaussianTimeCoordinates (ν i) (b i).1))
      (sharedBlocksLaw d ν) (Measure.pi fun i => simplexMeasure (ν i) h) := by
  let (i : Fin r) : IsProbabilityMeasure (simplexMeasure (ν i) h) :=
    isProbabilityMeasure_simplexMeasure (ν i) hh
  unfold sharedBlocksLaw
  apply measurePreserving_pi (fun i => randomTimeBridgeSeedLaw d (ν i))
    (fun i => simplexMeasure (ν i) h)
    (f := fun i (b : RandomTimeBridgeSeed d (ν i)) =>
      gaussianTimeArray (ν i) h (F i).1 (gaussianTimeCoordinates (ν i) b.1))
  intro i
  exact (show MeasurePreserving
    (fun g : ScalarNormalBlock (ν i+2) =>
      gaussianTimeArray (ν i) h (F i).1 (gaussianTimeCoordinates (ν i) g))
    (scalarNormalLaw (ν i+2)) (simplexMeasure (ν i) h) from
    ⟨(measurable_gaussianTimeArray (ν i) h (F i).1).comp
      (measurable_gaussianTimeCoordinates (ν i)), gaussianTimeArray_flat_law (ν i) hh (F i).1⟩).comp
        (measurePreserving_fst (μ := scalarNormalLaw (ν i+2)) (ν := scalarNormalLaw (ν i*d)))

/-- Actual fully guarded returned times are independent of the entire endpoint seed. -/
theorem sharedBatch_endpoint_seed_times_law (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) :
    (sharedSeedLaw d ν).map
      (fun s => (s.1, fun i => ((sharedBatch d ν h x F s).2 i).1)) =
      (scalarNormalLaw d).prod (Measure.pi fun i => simplexMeasure (ν i) h) := by
  have hp := (MeasurePreserving.id (scalarNormalLaw d)).prod
    (sharedRawTimes_preserving d ν hh F.2)
  calc
    _ = (sharedSeedLaw d ν).map (fun s => (s.1, fun i =>
        gaussianTimeArray (ν i) h (F.2 i).1 (gaussianTimeCoordinates (ν i) (s.2 i).1))) := by
      apply Measure.map_congr
      filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
      rw [sharedBatch_of_valid x F hs]
      refine Prod.ext rfl ?_
      funext i
      exact randomTimeBridge_fst d (ν i) h x _ (F.2 i) (s.2 i)
    _ = _ := hp.map_eq

/-- The actual shared endpoint and whole returned time family have product law. -/
theorem sharedBatch_endpoint_times_law (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) :
    (sharedSeedLaw d ν).map
      (fun s => ((sharedBatch d ν h x F s).1,
        fun i => ((sharedBatch d ν h x F s).2 i).1)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y => ENNReal.ofReal (heatDensity d h (y-x)))).prod
          (Measure.pi fun i => simplexMeasure (ν i) h) := by
  have he : MeasurePreserving (gaussianBridgeEndpoint d h x) (scalarNormalLaw d)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun y => ENNReal.ofReal (heatDensity d h (y-x)))) :=
    ⟨measurable_gaussianBridgeEndpoint d measurable_const measurable_const measurable_id,
      gaussianBridgeEndpoint_density d hh x⟩
  have hp := he.prod (sharedRawTimes_preserving d ν hh F.2)
  calc
    _ = (sharedSeedLaw d ν).map (fun s => (gaussianBridgeEndpoint d h x s.1, fun i =>
        gaussianTimeArray (ν i) h (F.2 i).1 (gaussianTimeCoordinates (ν i) (s.2 i).1))) := by
      apply Measure.map_congr
      filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
      rw [sharedBatch_of_valid x F hs]
      refine Prod.ext rfl ?_
      funext i
      exact randomTimeBridge_fst d (ν i) h x _ (F.2 i) (s.2 i)
    _ = _ := hp.map_eq

end SqrtDiffusion.Simulation
