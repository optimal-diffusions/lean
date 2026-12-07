import SqrtDiffusion.Simulation.GaussianBridgeFlatSeed
import SqrtDiffusion.Simulation.GaussianBridgeDensityProduct

/-!
# The actual random-time bridge: exact seeds, validity and complete fallback

The two independent scalar-normal blocks contain exactly `(n+2)+n*d`
coordinates. The outer raw-time validity flag is retained even when a caller's
fallback time array happens to be strictly ordered. No drift is evaluated.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SqrtDiffusion.Simulation

abbrev RandomTimeBridgeSeed (d n : ℕ) :=
  ScalarNormalBlock (n+2) × ScalarNormalBlock (n*d)
abbrev RandomTimeBridgeOutput (d n : ℕ) :=
  (Fin n → ℝ) × BridgePoints d n

/-- The disjoint time and bridge scalar-normal blocks. -/
def randomTimeBridgeSeedLaw (d n : ℕ) : Measure (RandomTimeBridgeSeed d n) :=
  (scalarNormalLaw (n+2)).prod (scalarNormalLaw (n*d))

instance (d n : ℕ) : IsProbabilityMeasure (randomTimeBridgeSeedLaw d n) := by
  unfold randomTimeBridgeSeedLaw
  infer_instance

/-- Split the first `n+2` coordinates from the final `n*d` coordinates. -/
def randomTimeBridgeFlatToSeed (d n : ℕ)
    (g : ScalarNormalBlock ((n+2)+n*d)) : RandomTimeBridgeSeed d n :=
  (fun i => g (finSumFinEquiv (Sum.inl i)),
   fun j => g (finSumFinEquiv (Sum.inr j)))

/-- Reconstruct every original coordinate, including when the bridge block is empty. -/
def randomTimeBridgeSeedToFlat (d n : ℕ)
    (g : RandomTimeBridgeSeed d n) : ScalarNormalBlock ((n+2)+n*d) :=
  fun k => Sum.elim g.1 g.2 (finSumFinEquiv.symm k)

@[simp] theorem randomTimeBridgeSeedToFlat_flatToSeed (d n : ℕ)
    (g : ScalarNormalBlock ((n+2)+n*d)) :
    randomTimeBridgeSeedToFlat d n (randomTimeBridgeFlatToSeed d n g) = g := by
  funext k
  unfold randomTimeBridgeSeedToFlat randomTimeBridgeFlatToSeed
  conv_rhs => rw [← finSumFinEquiv.apply_symm_apply k]
  cases finSumFinEquiv.symm k <;> rfl

@[simp] theorem randomTimeBridgeFlatToSeed_seedToFlat (d n : ℕ)
    (g : RandomTimeBridgeSeed d n) :
    randomTimeBridgeFlatToSeed d n (randomTimeBridgeSeedToFlat d n g) = g := by
  apply Prod.ext <;> funext i <;>
    simp [randomTimeBridgeFlatToSeed, randomTimeBridgeSeedToFlat]

lemma measurable_randomTimeBridgeFlatToSeed (d n : ℕ) :
    Measurable (randomTimeBridgeFlatToSeed d n) := by
  unfold randomTimeBridgeFlatToSeed
  fun_prop

lemma measurable_randomTimeBridgeSeedToFlat (d n : ℕ) :
    Measurable (randomTimeBridgeSeedToFlat d n) := by
  apply Measurable.of_eval
  intro k
  unfold randomTimeBridgeSeedToFlat
  cases finSumFinEquiv.symm k <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- A genuine coordinate equivalence: no normals are repeated or discarded. -/
def randomTimeBridgeFlatSeedEquiv (d n : ℕ) :
    ScalarNormalBlock ((n+2)+n*d) ≃ᵐ RandomTimeBridgeSeed d n where
  toFun := randomTimeBridgeFlatToSeed d n
  invFun := randomTimeBridgeSeedToFlat d n
  left_inv := randomTimeBridgeSeedToFlat_flatToSeed d n
  right_inv := randomTimeBridgeFlatToSeed_seedToFlat d n
  measurable_toFun := measurable_randomTimeBridgeFlatToSeed d n
  measurable_invFun := measurable_randomTimeBridgeSeedToFlat d n

lemma randomTimeBridgeFlatToSeed_preserving (d n : ℕ) :
    MeasurePreserving (randomTimeBridgeFlatToSeed d n)
      (scalarNormalLaw ((n+2)+n*d)) (randomTimeBridgeSeedLaw d n) := by
  have hr := measurePreserving_piCongrLeft
    (fun _ : Fin (n+2) ⊕ Fin (n*d) => gaussianReal 0 1) finSumFinEquiv.symm
  have hs := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (n+2) ⊕ Fin (n*d) => gaussianReal 0 1)
  convert hs.comp hr using 1
  · ext g <;> simp [randomTimeBridgeFlatToSeed,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
      MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  · rfl
  · rfl

lemma measurable_gaussianTimeCoordinates (n : ℕ) :
    Measurable (gaussianTimeCoordinates n) :=
  (gaussianTimeCoordinates_preserving n).measurable

/-- Joint normalization is measurable even at zero radius or nonpositive horizon. -/
lemma measurable_normalizedTimeArray_joint {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {h : Ω → ℝ} {w : Ω → TimeWeights n} (hh : Measurable h) (hw : Measurable w) :
    Measurable (fun ω => normalizedTimeArray n (h ω) (w ω)) := by
  apply Measurable.of_eval
  intro j
  exact (hh.mul ((measurable_timeWeightPrefix n j.castSucc).comp hw)).div
    ((measurable_timeWeightRadius n).comp hw)

lemma measurableSet_gaussianTimeValid_joint {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {h : Ω → ℝ} {g : Ω → GaussianTimeSeed n} (hh : Measurable h) (hg : Measurable g) :
    MeasurableSet {ω | gaussianTimeValid n (h ω) (g ω)} := by
  unfold gaussianTimeValid
  exact (measurableSet_lt measurable_const hh).inter
    (((measurableSet_timeWeightsPositive n).preimage
      ((measurable_gaussianTimeWeights n).comp hg)).inter
      (measurableSet_lt measurable_const
        ((measurable_timeWeightRadius n).comp ((measurable_gaussianTimeWeights n).comp hg))))

/-- The full parameter-measurable adapter for the audited time map. -/
lemma measurable_gaussianTimeArray_joint {Ω : Type*} [MeasurableSpace Ω] (n : ℕ)
    {h : Ω → ℝ} {fallback : Ω → Fin n → ℝ} {g : Ω → GaussianTimeSeed n}
    (hh : Measurable h) (hf : Measurable fallback) (hg : Measurable g) :
    Measurable (fun ω => gaussianTimeArray n (h ω) (fallback ω) (g ω)) := by
  unfold gaussianTimeArray
  exact Measurable.ite (measurableSet_gaussianTimeValid_joint n hh hg)
    (measurable_normalizedTimeArray_joint n hh ((measurable_gaussianTimeWeights n).comp hg)) hf

/-- Raw validity, not validity of the returned fallback times. -/
def randomTimeBridgeValid (d n : ℕ) (h : ℝ) (g : RandomTimeBridgeSeed d n) : Prop :=
  gaussianTimeValid n h (gaussianTimeCoordinates n g.1)

/-- On failure return the entire supplied pair, for every endpoint and bridge seed. -/
def randomTimeBridge (d n : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (fallback : RandomTimeBridgeOutput d n) (g : RandomTimeBridgeSeed d n) :
    RandomTimeBridgeOutput d n := by
  classical
  exact if randomTimeBridgeValid d n h g then
    let t := gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n g.1)
    (t, gaussianBridge d n h x y fallback.2 t (bridgeFlatToSeed d n g.2))
  else fallback

lemma measurableSet_randomTimeBridgeValid_joint {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    {h : Ω → ℝ} {g : Ω → RandomTimeBridgeSeed d n} (hh : Measurable h) (hg : Measurable g) :
    MeasurableSet {ω | randomTimeBridgeValid d n (h ω) (g ω)} :=
  measurableSet_gaussianTimeValid_joint n hh
    ((measurable_gaussianTimeCoordinates n).comp hg.fst)

lemma measurableSet_randomTimeBridgeValid (d n : ℕ) (h : ℝ) :
    MeasurableSet {g | randomTimeBridgeValid d n h g} :=
  measurableSet_randomTimeBridgeValid_joint d n measurable_const measurable_id

/-- All parameters may depend measurably on arbitrary previous data. -/
lemma measurable_randomTimeBridge {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    {h : Ω → ℝ} {x y : Ω → EuclideanSpace ℝ (Fin d)}
    {fallback : Ω → RandomTimeBridgeOutput d n} {g : Ω → RandomTimeBridgeSeed d n}
    (hh : Measurable h) (hx : Measurable x) (hy : Measurable y)
    (hf : Measurable fallback) (hg : Measurable g) :
    Measurable (fun ω => randomTimeBridge d n (h ω) (x ω) (y ω) (fallback ω) (g ω)) := by
  have ht := measurable_gaussianTimeArray_joint n hh hf.fst
    ((measurable_gaussianTimeCoordinates n).comp hg.fst)
  unfold randomTimeBridge
  exact Measurable.ite (measurableSet_randomTimeBridgeValid_joint d n hh hg)
    (ht.prodMk (measurable_gaussianBridge d n hh hx hy hf.snd ht
      ((measurable_bridgeFlatToSeed d n).comp hg.snd))) hf

lemma randomTimeBridgeValid_ae (d n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ g ∂randomTimeBridgeSeedLaw d n, randomTimeBridgeValid d n h g := by
  have hp := (gaussianTimeCoordinates_preserving n).comp
    (measurePreserving_fst (μ := scalarNormalLaw (n+2)) (ν := scalarNormalLaw (n*d)))
  have ha := gaussianTimeValid_ae n hh
  rw [← hp.map_eq] at ha
  exact ae_of_ae_map hp.measurable.aemeasurable ha

lemma randomTimeBridge_of_valid {d n : ℕ} {h : ℝ} (x y : EuclideanSpace ℝ (Fin d))
    (fallback : RandomTimeBridgeOutput d n) {g : RandomTimeBridgeSeed d n}
    (hg : randomTimeBridgeValid d n h g) :
    randomTimeBridge d n h x y fallback g =
      (gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n g.1),
       gaussianBridge d n h x y fallback.2
         (gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n g.1))
         (bridgeFlatToSeed d n g.2)) := by
  simp [randomTimeBridge, hg]

lemma randomTimeBridge_of_invalid {d n : ℕ} {h : ℝ} (x y : EuclideanSpace ℝ (Fin d))
    (fallback : RandomTimeBridgeOutput d n) {g : RandomTimeBridgeSeed d n}
    (hg : ¬randomTimeBridgeValid d n h g) :
    randomTimeBridge d n h x y fallback g = fallback := by
  simp [randomTimeBridge, hg]

lemma randomTimeBridge_of_nonpos {d n : ℕ} {h : ℝ} (hh : h ≤ 0)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n)
    (g : RandomTimeBridgeSeed d n) : randomTimeBridge d n h x y fallback g = fallback :=
  randomTimeBridge_of_invalid x y fallback (fun hg => (not_lt_of_ge hh) hg.1)

lemma randomTimeBridge_of_zero_denominator {d n : ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n)
    (g : RandomTimeBridgeSeed d n)
    (hg : timeWeightRadius n (gaussianTimeWeights n (gaussianTimeCoordinates n g.1)) = 0) :
    randomTimeBridge d n h x y fallback g = fallback := by
  apply randomTimeBridge_of_invalid
  intro hv
  exact (ne_of_gt hv.2.2) hg

lemma randomTimeBridge_times_mem_orderedTimes {d n : ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n)
    {g : RandomTimeBridgeSeed d n} (hg : randomTimeBridgeValid d n h g) :
    (randomTimeBridge d n h x y fallback g).1 ∈ orderedTimes n h := by
  rw [randomTimeBridge_of_valid x y fallback hg]
  exact gaussianTimeArray_mem_orderedTimes n h fallback.1 _ hg

lemma randomTimeBridge_gap_pos {d n : ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n)
    {g : RandomTimeBridgeSeed d n} (hg : randomTimeBridgeValid d n h g) (k : Fin (n+1)) :
    0 < bridgeGrid n h (randomTimeBridge d n h x y fallback g).1 k.succ -
      bridgeGrid n h (randomTimeBridge d n h x y fallback g).1 k.castSucc :=
  bridgeGrid_gap_pos n hg.1 (randomTimeBridge_times_mem_orderedTimes x y fallback hg) k

lemma randomTimeBridge_points_eq_bridgeRec {d n : ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n)
    {g : RandomTimeBridgeSeed d n} (hg : randomTimeBridgeValid d n h g) :
    (randomTimeBridge d n h x y fallback g).2 =
      bridgeRec n h x y (randomTimeBridge d n h x y fallback g).1
        (bridgeVectorNormals (bridgeFlatToSeed d n g.2)) := by
  rw [randomTimeBridge_of_valid x y fallback hg]
  exact gaussianBridge_of_valid x y fallback.2 _
    ⟨hg.1, gaussianTimeArray_mem_orderedTimes n h fallback.1 _ hg⟩

/-- Validity removes dependence on both components of the fallback. -/
lemma randomTimeBridge_fallback_eq_of_valid {d n : ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback₁ fallback₂ : RandomTimeBridgeOutput d n)
    {g : RandomTimeBridgeSeed d n} (hg : randomTimeBridgeValid d n h g) :
    randomTimeBridge d n h x y fallback₁ g = randomTimeBridge d n h x y fallback₂ g := by
  have ht : gaussianTimeArray n h fallback₁.1 (gaussianTimeCoordinates n g.1) =
      gaussianTimeArray n h fallback₂.1 (gaussianTimeCoordinates n g.1) := by
    have hv : gaussianTimeValid n h (gaussianTimeCoordinates n g.1) := hg
    simp only [gaussianTimeArray, ite_eq_left hv]
  apply Prod.ext
  · simpa only [randomTimeBridge_of_valid x y fallback₁ hg,
      randomTimeBridge_of_valid x y fallback₂ hg] using ht
  · rw [randomTimeBridge_points_eq_bridgeRec x y fallback₁ hg,
      randomTimeBridge_points_eq_bridgeRec x y fallback₂ hg]
    congr 1
    simpa only [randomTimeBridge_of_valid x y fallback₁ hg,
      randomTimeBridge_of_valid x y fallback₂ hg] using ht

lemma randomTimeBridge_fallback_ae_eq (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback₁ fallback₂ : RandomTimeBridgeOutput d n) :
    randomTimeBridge d n h x y fallback₁ =ᵐ[randomTimeBridgeSeedLaw d n]
      randomTimeBridge d n h x y fallback₂ := by
  filter_upwards [randomTimeBridgeValid_ae d n hh] with g hg
  exact randomTimeBridge_fallback_eq_of_valid x y fallback₁ fallback₂ hg

lemma randomTimeBridge_fallback_map_eq (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback₁ fallback₂ : RandomTimeBridgeOutput d n) :
    (randomTimeBridgeSeedLaw d n).map (randomTimeBridge d n h x y fallback₁) =
      (randomTimeBridgeSeedLaw d n).map (randomTimeBridge d n h x y fallback₂) :=
  Measure.map_congr (randomTimeBridge_fallback_ae_eq d n hh x y fallback₁ fallback₂)

/-- Law transport may omit the outer guard only almost everywhere. -/
lemma randomTimeBridge_ae_eq_pair (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : RandomTimeBridgeOutput d n) :
    randomTimeBridge d n h x y fallback =ᵐ[randomTimeBridgeSeedLaw d n]
      (fun g =>
        (gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n g.1),
         gaussianBridge d n h x y fallback.2
           (gaussianTimeArray n h fallback.1 (gaussianTimeCoordinates n g.1))
           (bridgeFlatToSeed d n g.2))) := by
  filter_upwards [randomTimeBridgeValid_ae d n hh] with g hg
  exact randomTimeBridge_of_valid x y fallback hg

end SqrtDiffusion.Simulation
