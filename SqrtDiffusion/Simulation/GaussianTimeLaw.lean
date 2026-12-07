import SqrtDiffusion.Simulation.NormalizedTimeGeometry
import SqrtDiffusion.Simulation.SimplexSampling

/-!
# The actual Gaussian normalized-time pushforward and independent radius

An iterated scalar beta/gamma change of variables proves the joint law. The
simplex factor is the actual density from B02, not a law supplied as a premise.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- The time array and the unnormalized total weight, kept jointly. -/
def normalizedTimeJoint (n : ℕ) (h : ℝ) (w : TimeWeights n) : (Fin n → ℝ) × ℝ :=
  (normalizedTimeArray n h w, timeWeightRadius n w)

lemma measurable_normalizedTimeJoint (n : ℕ) (h : ℝ) : Measurable (normalizedTimeJoint n h) :=
  (measurable_normalizedTimeArray n h).prodMk (measurable_timeWeightRadius n)

@[simp] lemma simplexMeasure_zero (h : ℝ) : simplexMeasure 0 h = volume := by
  simp [simplexMeasure, simplexDensity]

/-- Joint normalization of the genuine product-gamma law, with independent gamma radius. -/
theorem normalizedTimeJoint_preserving (n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (normalizedTimeJoint n h) (gammaTimeWeightsLaw n)
      ((simplexMeasure n h).prod (gammaMeasure (1+(n:ℝ)/2) 1)) := by
  induction n generalizing h with
  | zero =>
    have hpi : (Measure.pi fun _ : Fin 0 => gammaMeasure (1/2) 1) =
        (volume : Measure (Fin 0 → ℝ)) := by
      rw [Measure.pi_of_empty, Measure.volume_pi_eq_dirac]
    have hs := Measure.measurePreserving_swap
      (μ := gammaMeasure 1 1) (ν := (volume : Measure (Fin 0 → ℝ)))
    simp only [Nat.cast_zero, zero_div, add_zero, simplexMeasure_zero]
    unfold gammaTimeWeightsLaw
    rw [hpi]
    apply hs.congr (measurable_normalizedTimeJoint 0 h)
    apply Filter.Eventually.of_forall
    intro w
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · simp [normalizedTimeJoint, timeWeightRadius]
  | succ n ih =>
    let a : ℝ := 1+(n:ℝ)/2
    have ha : 0 < a := by dsimp [a]; positivity
    let : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha (by norm_num)
    let : IsProbabilityMeasure (gammaMeasure (a+1/2) 1) :=
      isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
    let : IsProbabilityMeasure (betaMeasure a (1/2)) := isProbabilityMeasureBeta ha (by norm_num)
    let : IsProbabilityMeasure (simplexMeasure n 1) := isProbabilityMeasure_simplexMeasure n zero_lt_one
    have h1 := (ih zero_lt_one).prod (MeasurePreserving.id (gammaMeasure (1/2) 1))
    have h2 := (measurePreserving_prodAssoc (simplexMeasure n 1)
      (gammaMeasure a 1) (gammaMeasure (1/2) 1)).comp h1
    have h3 := ((MeasurePreserving.id (simplexMeasure n 1)).prod
      (betaJoin_preserving ha (show (0:ℝ)<1/2 by norm_num))).comp h2
    have h4 := ((measurePreserving_prodAssoc (simplexMeasure n 1)
      (betaMeasure a (1/2)) (gammaMeasure (a+1/2) 1)).symm).comp h3
    have h5 := ((simplexExtend_preserving n hh).prod
      (MeasurePreserving.id (gammaMeasure (a+1/2) 1))).comp h4
    have hp : ∀ᵐ z ∂(gammaTimeWeightsLaw n).prod (gammaMeasure (1/2) 1),
        timeWeightsPositive n z.1 := by
      apply (Measure.ae_prod_iff_ae_ae
        ((measurableSet_timeWeightsPositive n).preimage measurable_fst)).2
      filter_upwards [gammaTimeWeights_positive_ae n] with w hw
      exact Filter.Eventually.of_forall fun _ => hw
    have h6 := h5.congr
      ((measurable_normalizedTimeJoint (n+1) h).comp (measurable_snocTimeWeight n)) (by
        filter_upwards [hp] with z hz
        change (simplexExtend n h (normalizedTimeArray n 1 z.1,
          timeWeightRadius n z.1 / (timeWeightRadius n z.1+z.2)),
          timeWeightRadius n z.1+z.2) = normalizedTimeJoint (n+1) h (snocTimeWeight n z)
        apply Prod.ext
        · exact (normalizedTimeArray_snoc n h z.1 z.2 (ne_of_gt (timeWeightRadius_pos hz))).symm
        · exact (timeWeightRadius_snoc n z.1 z.2).symm)
    refine ⟨measurable_normalizedTimeJoint (n+1) h, ?_⟩
    rw [← (snocTimeWeight_preserving n).map_eq,
      Measure.map_map (measurable_normalizedTimeJoint (n+1) h) (measurable_snocTimeWeight n)]
    convert h6.map_eq using 1
    congr 2
    dsimp [a]
    push_cast
    ring

/-- The actual `n+2` Gaussian draws have the desired time/radius joint product law. -/
theorem gaussianTimeJoint_law (n : ℕ) {h : ℝ} (hh : 0 < h) :
    (gaussianTimeSeedLaw n).map
      (fun g => (normalizedTimeArray n h (gaussianTimeWeights n g),
        timeWeightRadius n (gaussianTimeWeights n g))) =
      (simplexMeasure n h).prod (gammaMeasure (1+(n:ℝ)/2) 1) :=
  ((normalizedTimeJoint_preserving n hh).comp (gaussianTimeWeights_preserving n)).map_eq

/-- The total fallback routine has the same joint time/radius law. -/
theorem gaussianTimeArray_joint_law (n : ℕ) {h : ℝ} (hh : 0 < h) (fallback : Fin n → ℝ) :
    (gaussianTimeSeedLaw n).map
      (fun g => (gaussianTimeArray n h fallback g, timeWeightRadius n (gaussianTimeWeights n g))) =
      (simplexMeasure n h).prod (gammaMeasure (1+(n:ℝ)/2) 1) := by
  rw [← gaussianTimeJoint_law n hh]
  apply Measure.map_congr
  filter_upwards [gaussianTimeValid_ae n hh] with g hg
  simp [gaussianTimeArray, hg]

/-- The requested actual pushforward to the normalized finite-product Lebesgue density. -/
theorem gaussianTimeArray_law (n : ℕ) {h : ℝ} (hh : 0 < h) (fallback : Fin n → ℝ) :
    (gaussianTimeSeedLaw n).map (gaussianTimeArray n h fallback) = simplexMeasure n h := by
  let : IsProbabilityMeasure (gammaMeasure (1+(n:ℝ)/2) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  have hj : MeasurePreserving
      (fun g => (gaussianTimeArray n h fallback g, timeWeightRadius n (gaussianTimeWeights n g)))
      (gaussianTimeSeedLaw n) ((simplexMeasure n h).prod (gammaMeasure (1+(n:ℝ)/2) 1)) :=
    ⟨(measurable_gaussianTimeArray n h fallback).prodMk
      ((measurable_timeWeightRadius n).comp (measurable_gaussianTimeWeights n)),
      gaussianTimeArray_joint_law n hh fallback⟩
  exact (measurePreserving_fst.comp hj).map_eq

/-- The unused radius really is Gamma(1+n/2,1), without a distribution premise. -/
theorem gaussianTimeRadius_law (n : ℕ) :
    (gaussianTimeSeedLaw n).map (fun g => timeWeightRadius n (gaussianTimeWeights n g)) =
      gammaMeasure (1+(n:ℝ)/2) 1 := by
  let : IsProbabilityMeasure (simplexMeasure n 1) := isProbabilityMeasure_simplexMeasure n zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure (1+(n:ℝ)/2) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by norm_num)
  exact (measurePreserving_snd.comp
    ((normalizedTimeJoint_preserving n zero_lt_one).comp (gaussianTimeWeights_preserving n))).map_eq

/-- The source-facing law directly on an array of exactly `n+2` independent normals. -/
theorem gaussianTimeArray_flat_law (n : ℕ) {h : ℝ} (hh : 0 < h) (fallback : Fin n → ℝ) :
    (Measure.pi fun _ : Fin (n+2) => gaussianReal 0 1).map
      (fun g => gaussianTimeArray n h fallback (gaussianTimeCoordinates n g)) =
      volume.withDensity (simplexDensity n h) := by
  have hp : MeasurePreserving (gaussianTimeArray n h fallback)
      (gaussianTimeSeedLaw n) (simplexMeasure n h) :=
    ⟨measurable_gaussianTimeArray n h fallback, gaussianTimeArray_law n hh fallback⟩
  exact (hp.comp (gaussianTimeCoordinates_preserving n)).map_eq

/-- The flat-coordinate realization retains independence of the gamma radius. -/
theorem gaussianTimeArray_flat_joint_law (n : ℕ) {h : ℝ} (hh : 0 < h)
    (fallback : Fin n → ℝ) :
    (Measure.pi fun _ : Fin (n+2) => gaussianReal 0 1).map
      (fun g => (gaussianTimeArray n h fallback (gaussianTimeCoordinates n g),
        timeWeightRadius n (gaussianTimeWeights n (gaussianTimeCoordinates n g)))) =
      (volume.withDensity (simplexDensity n h)).prod (gammaMeasure (1+(n:ℝ)/2) 1) := by
  have hp : MeasurePreserving
      (fun g => (gaussianTimeArray n h fallback g, timeWeightRadius n (gaussianTimeWeights n g)))
      (gaussianTimeSeedLaw n) ((simplexMeasure n h).prod (gammaMeasure (1+(n:ℝ)/2) 1)) :=
    ⟨(measurable_gaussianTimeArray n h fallback).prodMk
      ((measurable_timeWeightRadius n).comp (measurable_gaussianTimeWeights n)),
      gaussianTimeArray_joint_law n hh fallback⟩
  exact (hp.comp (gaussianTimeCoordinates_preserving n)).map_eq

/-- Appending only this Gaussian block leaves an arbitrary earlier seed's law intact. -/
theorem gaussianTimeArray_raw_seed_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) {h : ℝ} (hh : 0 < h)
    (fallback : Fin n → ℝ) :
    (μ.prod (gaussianTimeSeedLaw n)).map
      (fun z => (z.1, gaussianTimeArray n h fallback z.2)) = μ.prod (simplexMeasure n h) := by
  have hp : MeasurePreserving (gaussianTimeArray n h fallback)
      (gaussianTimeSeedLaw n) (simplexMeasure n h) :=
    ⟨measurable_gaussianTimeArray n h fallback, gaussianTimeArray_law n hh fallback⟩
  exact ((MeasurePreserving.id μ).prod hp).map_eq

end SqrtDiffusion.Simulation
