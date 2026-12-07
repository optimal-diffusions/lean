import SqrtDiffusion.Diffusion.FilteredCompensatedFutureVector
import SqrtDiffusion.Diffusion.FilteredBrownianFiniteRefinement

/-! Exact preservation of actual densities under deterministic covering
refinements on the original arbitrary filtered probability space. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N M : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

omit [MeasurableSpace Ω] in
/-- Exact pathwise energy preservation, including added nodes outside old support. -/
theorem filteredPredictableEnergy_refinement
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) :
    filteredPredictableEnergy fine (filteredRefinedCoefficients times theta fine) (Fin.last M) =
      filteredPredictableEnergy times theta (Fin.last N) := by
  funext ω
  rw [filteredPredictableEnergy_eq_integral_field_sq fine hfine,
    filteredPredictableEnergy_eq_integral_field_sq times htimes,
    filteredPredictableField_refinement times htimes theta fine hfine hcover]

omit [MeasurableSpace Ω] in
/-- The actual terminal exponential is identical on every original sample point. -/
theorem filteredPredictableExponential_refinement
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ) :
    filteredPredictableExponential (B := B) fine (filteredRefinedCoefficients times theta fine)
      lambda (Fin.last M) = filteredPredictableExponential (B := B) times theta lambda (Fin.last N) := by
  funext ω
  unfold filteredPredictableExponential
  rw [congrFun (filteredPredictableSum_refinement B times htimes theta fine hfine hcover) ω,
    congrFun (filteredPredictableEnergy_refinement times htimes theta fine hfine hcover) ω]

/-- Refined future vectors retain the original finite density and its original
full-past event mass under the tilted law, without positive-mass division. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_refined_future_vectorLaw
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ)
    (start : Fin (M+1)) (A : Set Ω) (hA : MeasurableSet[F (fine start)] A) :
    let Qt := Q.withDensity (fun ω => ENNReal.ofReal
      (filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω))
    Measure.map (filteredCompensatedFutureVector (B := B) fine
      (filteredRefinedCoefficients times theta fine) lambda start) (Qt.restrict A) =
      Qt A • Measure.map (fun (ω : Ω) (j : Fin M) => if j.val < start.val then 0 else
        filteredDriverIncrement (B := B) (fine j.castSucc) (fine j.succ) ω) Q := by
  have h := hB.finiteExponential_compensated_future_vectorLaw fine hfine
    (filteredRefinedCoefficients times theta fine)
    (measurable_filteredRefinedCoefficients_at times theta htheta fine) lambda start A hA
  simpa only [filteredPredictableExponential_refinement times htimes theta fine hfine hcover lambda] using h

end SqrtDiffusion.Diffusion
