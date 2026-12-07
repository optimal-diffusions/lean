import SqrtDiffusion.Diffusion.BrownianCompensatedFutureLaw
import SqrtDiffusion.Diffusion.BrownianAdaptedBilinear

/-! # Bounded original-prefix contractions under the actual terminal tilt

The prefix distribution is its actual law under the terminal tilted measure. Only the centered compensated
future has the Brownian path law. Operators are explicit measurable functions of
the full original prefix, without changing the label law or filtration.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)

theorem brownianCompensatedPath_prefix_linearMap {s t : Icc a b} (hst : s ≤ t)
    (F : H × VectorPath a s.val ι → EuclideanSpace ℝ ι →L[ℝ] ℝ) (hF : Measurable F)
    {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M) :
    Integrable (fun ω => F (prefixObservation s ω) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s)) (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) ∧
      (∫ ω, F (prefixObservation s ω) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s) ∂(brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)) = 0 := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let ν := ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)).map (prefixObservation s)
  let T := fun ω => (prefixObservation s ω,
    vectorFuture s.property.1 s.property.2 ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω))
  have hT : Measurable T := (measurable_prefixObservation s).prodMk
    ((measurable_vectorFuture s.property.1 s.property.2).comp
      (measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda))
  have hν : IsProbabilityMeasure ν := inferInstance
  let := hν
  have hlaw : ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)).map T = ν.prod (vectorPathLaw s.property.2 ι) :=
    brownianCompensatedPath_joint_future_law hab μ Theta hTheta hK hbound lambda s
  let s₀ : Icc s.val b := ⟨s.val, le_rfl, s.property.2⟩
  let t₀ : Icc s.val b := ⟨t.val, hst, t.property.2⟩
  have hh : s₀ ≤ t₀ := hst
  let g := fun p : (H × VectorPath a s.val ι) × VectorPath s.val b ι =>
    F p.1 (brownianVectorIncrement s₀ t₀ p)
  have hg := brownianHistory_linearMap s.property.2 ν hh (fun p => F p.1)
    (measurable_label_at s.property.2 s₀ F hF) (fun p => hM p.1)
  change Integrable g (ν.prod (vectorPathLaw s.property.2 ι)) ∧
    (∫ p, g p ∂ν.prod (vectorPathLaw s.property.2 ι)) = 0 at hg
  rw [← hlaw] at hg
  have hi := (integrable_map_measure hg.1.aestronglyMeasurable hT.aemeasurable).1 hg.1
  have he := integral_map hT.aemeasurable hg.1.aestronglyMeasurable
  have hc : (fun ω => g (T ω)) = fun ω => F (prefixObservation s ω) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s) := by
    funext ω
    simp [g, T, brownianVectorIncrement, brownianValue, vectorFuture, s₀, t₀]
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, hc] using hi
  · rw [← hc, ← he]
    exact hg.2

theorem brownianCompensatedPath_prefix_bilinearMap {s t : Icc a b} (hst : s ≤ t)
    (F : H × VectorPath a s.val ι → EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ) (hF : Measurable F)
    {M : ℝ} (hM : ∀ p, ‖F p‖ ≤ M) :
    Integrable (fun ω => F (prefixObservation s ω) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s)) (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) ∧
      (∫ ω, F (prefixObservation s ω) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s) ∂(brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)) = (t.val-s.val) *
        (∫ ω, ∑ i, F (prefixObservation s ω) (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ i) ∂(brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let ν := ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)).map (prefixObservation s)
  let T := fun ω => (prefixObservation s ω,
    vectorFuture s.property.1 s.property.2 ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω))
  have hT : Measurable T := (measurable_prefixObservation s).prodMk
    ((measurable_vectorFuture s.property.1 s.property.2).comp
      (measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda))
  have hν : IsProbabilityMeasure ν := inferInstance
  let := hν
  have hlaw : ((brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)).map T = ν.prod (vectorPathLaw s.property.2 ι) :=
    brownianCompensatedPath_joint_future_law hab μ Theta hTheta hK hbound lambda s
  let s₀ : Icc s.val b := ⟨s.val, le_rfl, s.property.2⟩
  let t₀ : Icc s.val b := ⟨t.val, hst, t.property.2⟩
  have hh : s₀ ≤ t₀ := hst
  let g := fun p : (H × VectorPath a s.val ι) × VectorPath s.val b ι =>
    F p.1 (brownianVectorIncrement s₀ t₀ p) (brownianVectorIncrement s₀ t₀ p)
  have hg := brownianHistory_bilinearMap s.property.2 ν hh (fun p => F p.1)
    (measurable_label_at s.property.2 s₀ F hF) (fun p => hM p.1)
  change Integrable g (ν.prod (vectorPathLaw s.property.2 ι)) ∧
    (∫ p, g p ∂ν.prod (vectorPathLaw s.property.2 ι)) = (t.val-s.val) * (∫ p, ∑ i, F p.1 (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i) ∂ν.prod (vectorPathLaw s.property.2 ι)) at hg
  rw [← hlaw] at hg
  have hi := (integrable_map_measure hg.1.aestronglyMeasurable hT.aemeasurable).1 hg.1
  have he := integral_map hT.aemeasurable hg.1.aestronglyMeasurable
  have hc : (fun ω => g (T ω)) = fun ω => F (prefixObservation s ω) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s) ((brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω t - (brownianCompensatedPath hab Theta hTheta hK hbound lambda) ω s) := by
    funext ω
    simp [g, T, brownianVectorIncrement, brownianValue, vectorFuture, s₀, t₀]
  have htr : Measurable (fun p : (H × VectorPath a s.val ι) × VectorPath s.val b ι =>
      ∑ i, F p.1 (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i)) := by
    apply Finset.measurable_sum
    intro i _
    exact (show Continuous (fun A : (EuclideanSpace ℝ ι) →L[ℝ]
        (EuclideanSpace ℝ ι) →L[ℝ] ℝ =>
        A (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i)) by fun_prop).measurable.comp
      (hF.comp measurable_fst)
  have htrace := integral_map (μ := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda) hT.aemeasurable htr.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, hc] using hi
  · rw [← hc, ← he]
    rw [hg.2, htrace]

end SqrtDiffusion.Diffusion
