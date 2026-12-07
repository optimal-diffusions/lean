import SqrtDiffusion.Simulation.SharedEndpointLaw
import SqrtDiffusion.Simulation.SharedEndpointTransport

/-! The whole time family and one order's complete increment vector.
No product law across different orders' increment vectors is asserted. -/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace SqrtDiffusion.Simulation

abbrev SharedTimeSeeds {r : ℕ} (ν : Fin r → ℕ) := (i : Fin r) → ScalarNormalBlock (ν i+2)
abbrev SharedBridgeSeeds (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :=
  (i : Fin r) → ScalarNormalBlock (ν i*d)

/-- Move every time block first, then the single endpoint and all bridge blocks. -/
def sharedIncrementSeedReorder (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (s : SharedSeed d ν) :
    SharedTimeSeeds ν × (ScalarNormalBlock d × SharedBridgeSeeds d ν) :=
  (fun i => (s.2 i).1, (s.1, fun i => (s.2 i).2))

lemma sharedIncrementSeedReorder_preserving (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :
    MeasurePreserving (sharedIncrementSeedReorder d ν) (sharedSeedLaw d ν)
      ((Measure.pi fun i => scalarNormalLaw (ν i+2)).prod
        ((scalarNormalLaw d).prod (Measure.pi fun i => scalarNormalLaw (ν i*d)))) := by
  have hp := (MeasurePreserving.id (scalarNormalLaw d)).prod
    (dependentPiProdEquiv_preserving
      (fun i => scalarNormalLaw (ν i+2)) (fun i => scalarNormalLaw (ν i*d)))
  have ha := (measurePreserving_prodAssoc (scalarNormalLaw d)
    (Measure.pi fun i => scalarNormalLaw (ν i+2))
    (Measure.pi fun i => scalarNormalLaw (ν i*d))).symm
  have hs : MeasurePreserving
      (@Prod.swap (ScalarNormalBlock d) (SharedTimeSeeds ν))
      ((scalarNormalLaw d).prod (Measure.pi fun i => scalarNormalLaw (ν i+2)))
      ((Measure.pi fun i => scalarNormalLaw (ν i+2)).prod (scalarNormalLaw d)) :=
    Measure.measurePreserving_swap
  have hz := hs.prod (MeasurePreserving.id (Measure.pi fun i => scalarNormalLaw (ν i*d)))
  have hb := measurePreserving_prodAssoc (Measure.pi fun i => scalarNormalLaw (ν i+2))
    (scalarNormalLaw d) (Measure.pi fun i => scalarNormalLaw (ν i*d))
  exact hb.comp (hz.comp (ha.comp hp))

/-- Compute increments directly from the full returned batch, even on fallback. -/
def sharedBatchIncrements (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) (s : SharedSeed d ν) :
    BridgeVectorSeed d (ν i+1) :=
  let q := sharedBatch d ν h x F s
  let τ := bridgeGrid (ν i) h (q.2 i).1
  let v := bridgeCompletePoints (ν i) x q.1 (q.2 i).2
  fun k => (Real.sqrt (2*(τ k.succ-τ k.castSucc)))⁻¹ • (v k.succ-v k.castSucc)

lemma measurable_sharedBatchIncrements {Ω : Type*} [MeasurableSpace Ω]
    (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (i : Fin r) {h : Ω → ℝ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} {F : Ω → SharedOutput d ν} {s : Ω → SharedSeed d ν}
    (hh : Measurable h) (hx : Measurable x) (hF : Measurable F) (hs : Measurable s) :
    Measurable (fun ω => sharedBatchIncrements d ν (h ω) (x ω) (F ω) i (s ω)) := by
  have hq := measurable_sharedBatch d ν hh hx hF hs
  have hi := (measurable_pi_apply i).comp hq.snd
  have hτ := measurable_bridgeGrid_joint (ν i) hh hi.fst
  have hv := measurable_bridgeCompletePoints (ν i) hx hq.fst hi.snd
  apply Measurable.of_eval
  intro k
  exact (((measurable_pi_apply k.succ).comp hτ).sub
    ((measurable_pi_apply k.castSucc).comp hτ)).const_mul 2 |>.sqrt.inv.smul
    (((measurable_pi_apply k.succ).comp hv).sub ((measurable_pi_apply k.castSucc).comp hv))

lemma sharedBatchIncrements_of_valid {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) : sharedBatchIncrements d ν h x F i s =
      randomTimeBridgeIncrements d (ν i) h x (F.2 i) (s.1,s.2 i) := by
  simp only [sharedBatchIncrements, sharedBatch_of_valid x F hs, randomTimeBridgeIncrements]

/-- Every returned time array is independent of this one order's complete Gaussian vector. -/
theorem sharedBatch_all_times_increments_law (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) :
    (sharedSeedLaw d ν).map (fun s =>
      ((fun j => ((sharedBatch d ν h x F s).2 j).1), sharedBatchIncrements d ν h x F i s)) =
      (Measure.pi fun j => simplexMeasure (ν j) h).prod
        (Measure.pi fun _ : Fin (ν i+1) => stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let T : SharedTimeSeeds ν → (j : Fin r) → Fin (ν j) → ℝ := fun a j =>
    gaussianTimeArray (ν j) h (F.2 j).1 (gaussianTimeCoordinates (ν j) (a j))
  let G : SharedTimeSeeds ν → ScalarNormalBlock d × SharedBridgeSeeds d ν →
      BridgeVectorSeed d (ν i+1) := fun a p =>
    bridgeStandardizedIncrements d (ν i) h x (T a i) (p.1, bridgeFlatToSeed d (ν i) (p.2 i))
  let (j : Fin r) : IsProbabilityMeasure (simplexMeasure (ν j) h) :=
    isProbabilityMeasure_simplexMeasure (ν j) hh
  have hT : MeasurePreserving T (Measure.pi fun j => scalarNormalLaw (ν j+2))
      (Measure.pi fun j => simplexMeasure (ν j) h) := by
    apply measurePreserving_pi (fun j => scalarNormalLaw (ν j+2))
      (fun j => simplexMeasure (ν j) h)
      (f := fun j a => gaussianTimeArray (ν j) h (F.2 j).1 (gaussianTimeCoordinates (ν j) a))
    intro j
    exact ⟨(measurable_gaussianTimeArray (ν j) h (F.2 j).1).comp
      (measurable_gaussianTimeCoordinates (ν j)), gaussianTimeArray_flat_law (ν j) hh (F.2 j).1⟩
  have hG : Measurable (Function.uncurry G) :=
    measurable_bridgeStandardizedIncrements d (ν i) measurable_const measurable_const
      ((measurable_pi_apply i).comp (hT.measurable.comp measurable_fst))
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_bridgeFlatToSeed d (ν i)).comp
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  have ha : ∀ᵐ a ∂(Measure.pi fun j => scalarNormalLaw (ν j+2)),
      ((scalarNormalLaw d).prod (Measure.pi fun j => scalarNormalLaw (ν j*d))).map (G a) =
        Measure.pi fun _ : Fin (ν i+1) => stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have hti := (measurePreserving_eval (fun j => simplexMeasure (ν j) h) i).comp hT
    have ho := simplexMeasure_ae_orderedTimes (ν i) (h := h)
    rw [← hti.map_eq] at ho
    filter_upwards [ae_of_ae_map hti.measurable.aemeasurable ho] with a ha
    have hp := (MeasurePreserving.id (scalarNormalLaw d)).prod
      ((bridgeFlatToSeed_preserving d (ν i)).comp
        (measurePreserving_eval (fun j => scalarNormalLaw (ν j*d)) i))
    exact ((bridgeStandardizedIncrements_preserving d (ν i) hh x ha).comp hp).map_eq
  have hp := (hT.skew_product hG ha).comp (sharedIncrementSeedReorder_preserving d ν)
  calc
    _ = (sharedSeedLaw d ν).map (fun s =>
        (T (fun j => (s.2 j).1), G (fun j => (s.2 j).1) (s.1, fun j => (s.2 j).2))) := by
      apply Measure.map_congr
      filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
      refine Prod.ext ?_ ?_
      · funext j
        rw [sharedBatch_of_valid x F hs]
        exact randomTimeBridge_fst d (ν j) h x _ (F.2 j) (s.2 j)
      · rw [sharedBatchIncrements_of_valid x F i hs]
        exact randomTimeBridgeIncrements_eq_primitive_of_valid x (F.2 i) (s.1,s.2 i) (hs.2 i)
    _ = _ := hp.map_eq

end SqrtDiffusion.Simulation
