import SqrtDiffusion.Simulation.RandomTimeBridgeGeometry
import SqrtDiffusion.Simulation.RandomTimeBridgeTransport
import SqrtDiffusion.Simulation.GaussianBridgeDensityProduct

/-!
# Actual random-time Gaussian bridge density

The sampler uses disjoint scalar normal blocks and retains its raw validity
flag. The section density is used only almost everywhere in the proved simplex
law; invalid sections are not asserted to have Lebesgue densities.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Explicit product-Lebesgue density, rather than a definition by sampler law. -/
def randomTimeBridgeDensity (d n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : RandomTimeBridgeOutput d n) : ℝ≥0∞ :=
  simplexDensity n h q.1 * ENNReal.ofReal (bridgeDensity d n h x y q.1 q.2)

/-- The named target measure is independently defined by its source density. -/
def randomTimeBridgeLaw (d n : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    Measure (RandomTimeBridgeOutput d n) :=
  ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (BridgePoints d n))).withDensity
    (randomTimeBridgeDensity d n h x y)

lemma measurable_randomTimeBridgeDensity (d n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : Measurable (randomTimeBridgeDensity d n h x y) :=
  ((simplexDensity_measurable n h).comp measurable_fst).mul
    (measurable_bridgeDensity d n measurable_const measurable_const measurable_const
      measurable_fst measurable_snd).ennreal_ofReal

/-- Fixed-endpoint actual joint law, for every endpoint and every complete fallback. -/
theorem randomTimeBridge_joint_density (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    (randomTimeBridgeSeedLaw d n).map (randomTimeBridge d n h x y fallback) =
      randomTimeBridgeLaw d n h x y := by
  let f : ScalarNormalBlock (n+2) → (Fin n → ℝ) := fun g =>
    gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n g)
  let g : (Fin n → ℝ) → ScalarNormalBlock (n*d) → BridgePoints d n := fun t z =>
    gaussianBridge d n h x y fallback.2 t (bridgeFlatToSeed d n z)
  have hf : Measurable f := (measurable_gaussianTimeArray n h fallback.1).comp
    (gaussianTimeCoordinates_preserving n).measurable
  have hg : Measurable (fun z : (Fin n → ℝ) × ScalarNormalBlock (n*d) => g z.1 z.2) :=
    measurable_gaussianBridge d n measurable_const measurable_const measurable_const
      measurable_const measurable_fst ((measurable_bridgeFlatToSeed d n).comp measurable_snd)
  have hq : Measurable (fun z : RandomTimeBridgeOutput d n =>
      ENNReal.ofReal (bridgeDensity d n h x y z.1 z.2)) :=
    (measurable_bridgeDensity d n measurable_const measurable_const measurable_const
      measurable_fst measurable_snd).ennreal_ofReal
  have hs := map_sequential_withDensity_ae (scalarNormalLaw (n+2)) (scalarNormalLaw (n*d))
    (volume : Measure (Fin n → ℝ)) (volume : Measure (BridgePoints d n)) f g
    (simplexDensity n h) (fun t z => ENNReal.ofReal (bridgeDensity d n h x y t z))
    hf hg (simplexDensity_measurable n h) hq (gaussianTimeArray_flat_law n hh fallback.1) (by
      filter_upwards [simplexMeasure_ae_orderedTimes n (h := h)] with t ht
      exact (gaussianBridge_flat_map d n h x y fallback.2 t).trans
        (gaussianBridge_density d n hh x y fallback.2 ht))
  calc
    _ = (randomTimeBridgeSeedLaw d n).map
        (fun z => (f z.1, g (f z.1) z.2)) := by
      apply Measure.map_congr
      filter_upwards [randomTimeBridgeValid_ae d n hh] with z hz
      simp only [f, g, randomTimeBridge, ite_eq_left hz]
    _ = _ := hs

/-- The same law from exactly `(n+2)+n*d` scalar normals and a bijective split. -/
theorem randomTimeBridge_flat_joint_density (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    (scalarNormalLaw ((n+2)+n*d)).map
      (fun z => randomTimeBridge d n h x y fallback (randomTimeBridgeFlatToSeed d n z)) =
        randomTimeBridgeLaw d n h x y := by
  have hm : Measurable (randomTimeBridge d n h x y fallback) :=
    measurable_randomTimeBridge d n measurable_const measurable_const measurable_const
      measurable_const measurable_id
  have hp : MeasurePreserving (randomTimeBridge d n h x y fallback)
      (randomTimeBridgeSeedLaw d n) (randomTimeBridgeLaw d n h x y) :=
    ⟨hm, randomTimeBridge_joint_density d n hh x y fallback⟩
  exact (hp.comp (randomTimeBridgeFlatToSeed_preserving d n)).map_eq

/-- Exposes the complete `n+1` heat factors and original endpoint denominator. -/
lemma randomTimeBridgeDensity_eq_prod (d n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : RandomTimeBridgeOutput d n) :
    randomTimeBridgeDensity d n h x y q = simplexDensity n h q.1 *
      ENNReal.ofReal ((∏ k : Fin (n+1),
        heatDensity d (bridgeGrid n h q.1 k.succ - bridgeGrid n h q.1 k.castSucc)
          (bridgeCompletePoints n x y q.2 k.succ - bridgeCompletePoints n x y q.2 k.castSucc)) /
            heatDensity d h (y-x)) := by
  rw [randomTimeBridgeDensity, bridgeDensity_eq_prod_div]

/-- Off-simplex points receive zero density, regardless of their bridge coordinates. -/
lemma randomTimeBridgeDensity_of_not_ordered (d n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : RandomTimeBridgeOutput d n)
    (hq : q.1 ∉ orderedTimes n h) : randomTimeBridgeDensity d n h x y q = 0 := by
  simp [randomTimeBridgeDensity, simplexDensity, hq]

/-- Normalization follows from the actual probability input and proved map law. -/
theorem isProbabilityMeasure_randomTimeBridgeLaw (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (randomTimeBridgeLaw d n h x y) := by
  let fallback : RandomTimeBridgeOutput d n := (fun _ => 0, fun _ => x)
  rw [← randomTimeBridge_joint_density d n hh x y fallback]
  infer_instance

/-- The returned time array agrees pointwise with the total audited time sampler. -/
lemma randomTimeBridge_fst (d n : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (fallback : RandomTimeBridgeOutput d n) (g : RandomTimeBridgeSeed d n) :
    (randomTimeBridge d n h x y fallback g).1 =
      gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n g.1) := by
  classical
  by_cases hg : randomTimeBridgeValid d n h g
  · simp [randomTimeBridge, hg]
  · rw [randomTimeBridge_of_invalid x y fallback hg]
    exact (gaussianTimeArray_of_invalid n h fallback.1 (gaussianTimeCoordinates n g.1) hg).symm

/-- The time marginal is derived from the actual time map and joint bridge law. -/
theorem randomTimeBridgeLaw_time_marginal (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (randomTimeBridgeLaw d n h x y).map Prod.fst = simplexMeasure n h := by
  let fallback : RandomTimeBridgeOutput d n := (fun _ => 0, fun _ => x)
  have hm : Measurable (randomTimeBridge d n h x y fallback) :=
    measurable_randomTimeBridge d n measurable_const measurable_const measurable_const
      measurable_const measurable_id
  rw [← randomTimeBridge_joint_density d n hh x y fallback, Measure.map_map measurable_fst hm]
  have he : (Prod.fst ∘ randomTimeBridge d n h x y fallback) =
      (fun z : ScalarNormalBlock (n+2) => gaussianTimeArray n h fallback.1
        (gaussianTimeCoordinates n z)) ∘ Prod.fst := by
    funext z
    exact randomTimeBridge_fst d n h x y fallback z
  rw [he]
  have ht : MeasurePreserving (fun z : ScalarNormalBlock (n+2) =>
      gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n z))
      (scalarNormalLaw (n+2)) (simplexMeasure n h) :=
    ⟨(measurable_gaussianTimeArray n h fallback.1).comp
      (gaussianTimeCoordinates_preserving n).measurable, gaussianTimeArray_flat_law n hh fallback.1⟩
  exact (ht.comp (measurePreserving_fst (μ := scalarNormalLaw (n+2))
    (ν := scalarNormalLaw (n*d)))).map_eq

/-- The exact source gamma factor uses only forward-gap inverse square roots. -/
lemma randomTimeBridgeDensity_eq_source (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (q : RandomTimeBridgeOutput d n)
    (hq : q.1 ∈ orderedTimes n h) :
    randomTimeBridgeDensity d n h x y q =
      ENNReal.ofReal
        (Real.Gamma (1+(n:ℝ)/2) / (h^((n:ℝ)/2) * Real.Gamma (1/2)^n) *
          ∏ j, (forwardGap n h q.1 j)^(-(1/2:ℝ))) *
      ENNReal.ofReal ((∏ k : Fin (n+1),
        heatDensity d (bridgeGrid n h q.1 k.succ - bridgeGrid n h q.1 k.castSucc)
          (bridgeCompletePoints n x y q.2 k.succ - bridgeCompletePoints n x y q.2 k.castSucc)) /
            heatDensity d h (y-x)) := by
  rw [randomTimeBridgeDensity_eq_prod, simplexDensity_eq_source hh hq]

/-- Numerical normalization, derived from the actual sampler's probability law. -/
theorem lintegral_randomTimeBridgeDensity (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ q, randomTimeBridgeDensity d n h x y q
      ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure (BridgePoints d n)))) = 1 := by
  let := isProbabilityMeasure_randomTimeBridgeLaw d n hh x y
  simpa only [randomTimeBridgeLaw, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using measure_univ (μ := randomTimeBridgeLaw d n h x y)

@[simp] lemma randomTimeBridgeDensity_order_zero (d : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (q : RandomTimeBridgeOutput d 0) :
    randomTimeBridgeDensity d 0 h x y q = 1 := by
  simp [randomTimeBridgeDensity, bridgeDensity_zero d hh, simplexDensity]

@[simp] lemma randomTimeBridgeDensity_dim_zero (n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin 0)) (q : RandomTimeBridgeOutput 0 n) :
    randomTimeBridgeDensity 0 n h x y q = simplexDensity n h q.1 := by
  simp [randomTimeBridgeDensity]

end SqrtDiffusion.Simulation
