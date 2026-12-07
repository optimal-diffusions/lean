import SqrtDiffusion.Simulation.GaussianBridgeLaw
import Mathlib.Probability.ProductMeasure

/-!
# Flat scalar normal input for the finite Gaussian bridge

This is an explicit bijective reindexing of the original `n*d` scalar normals,
with flat index `j + d*i` for time index `i` and spatial coordinate `j`.
The product law and the full total bridge pushforward hold also when `n=0`
or `d=0`. No positive-time or Gaussian-law premise is needed for this adapter.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Read row `i`, coordinate `j` from a flat scalar normal block. -/
def bridgeFlatToSeed (d n : ℕ) (z : ScalarNormalBlock (n*d)) :
    BridgeNormalSeed d n :=
  fun i j => z (finProdFinEquiv (i,j))

/-- The exact inverse reindexing, including either empty-index case. -/
def bridgeSeedToFlat (d n : ℕ) (g : BridgeNormalSeed d n) :
    ScalarNormalBlock (n*d) :=
  fun k => g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp] theorem bridgeSeedToFlat_flatToSeed (d n : ℕ) (z : ScalarNormalBlock (n*d)) :
    bridgeSeedToFlat d n (bridgeFlatToSeed d n z) = z := by
  funext k
  exact congrArg z (finProdFinEquiv.apply_symm_apply k)

@[simp] theorem bridgeFlatToSeed_seedToFlat (d n : ℕ) (g : BridgeNormalSeed d n) :
    bridgeFlatToSeed d n (bridgeSeedToFlat d n g) = g := by
  funext i j
  simp [bridgeSeedToFlat, bridgeFlatToSeed]

lemma measurable_bridgeFlatToSeed (d n : ℕ) : Measurable (bridgeFlatToSeed d n) := by
  unfold bridgeFlatToSeed
  fun_prop

lemma measurable_bridgeSeedToFlat (d n : ℕ) : Measurable (bridgeSeedToFlat d n) := by
  unfold bridgeSeedToFlat
  fun_prop

/-- No samples are discarded, duplicated, or newly generated. -/
def bridgeFlatSeedEquiv (d n : ℕ) :
    ScalarNormalBlock (n*d) ≃ᵐ BridgeNormalSeed d n where
  toFun := bridgeFlatToSeed d n
  invFun := bridgeSeedToFlat d n
  left_inv := bridgeSeedToFlat_flatToSeed d n
  right_inv := bridgeFlatToSeed_seedToFlat d n
  measurable_toFun := measurable_bridgeFlatToSeed d n
  measurable_invFun := measurable_bridgeSeedToFlat d n

/-- The flat `n*d` independent scalar standard normals give exactly the
nested raw scalar law used by the audited bridge construction. -/
lemma bridgeFlatToSeed_preserving (d n : ℕ) :
    MeasurePreserving (bridgeFlatToSeed d n)
      (scalarNormalLaw (n*d)) (bridgeNormalLaw d n) := by
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin d) ℝ)
      (Measure.pi fun _ : Fin n × Fin d => gaussianReal 0 1)
      (bridgeNormalLaw d n) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [Measure.infinitePi_eq_pi, bridgeNormalLaw, scalarNormalLaw] using
      Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin d) => gaussianReal 0 1)
  have hr := measurePreserving_piCongrLeft
    (fun _ : Fin n × Fin d => gaussianReal 0 1) finProdFinEquiv.symm
  convert hc.comp hr using 1
  · ext z i j
    simp [bridgeFlatToSeed, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  · rfl

/-- Total-map identity: this also preserves the caller's complete fallback. -/
theorem gaussianBridge_flat_map (d n : ℕ) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    (t : Fin n → ℝ) :
    (scalarNormalLaw (n*d)).map
      (fun z => gaussianBridge d n h x y fallback t (bridgeFlatToSeed d n z)) =
    (bridgeNormalLaw d n).map (gaussianBridge d n h x y fallback t) := by
  have hm : Measurable (gaussianBridge d n h x y fallback t) :=
    measurable_gaussianBridge d n measurable_const measurable_const measurable_const
      measurable_const measurable_const measurable_id
  rw [← (bridgeFlatToSeed_preserving d n).map_eq, Measure.map_map hm
    (measurable_bridgeFlatToSeed d n)]
  rfl

end SqrtDiffusion.Simulation
