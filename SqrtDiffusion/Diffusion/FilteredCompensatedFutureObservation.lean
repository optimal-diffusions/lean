import SqrtDiffusion.Diffusion.FilteredCompensatedFutureAggregation
import SqrtDiffusion.Diffusion.BrownianCompensatedFutureObservation

/-! Arbitrary deterministic future observations on the original filtered
probability space under the actual finite density. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N M : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}

/-- Future observations retain every event of the original past and its tilted
mass. Observation times may repeat, be unordered, or form an empty family. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_future_observationLaw
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (s : Icc a b) (query : Fin M → Icc a b)
    (hquery : ∀ q, s≤query q) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    let Qt := Q.withDensity (fun ω => ENNReal.ofReal
      (filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω))
    Measure.map (fun ω q => B ω (query q)-B ω s-
      lambda • (∫ t in Icc s.val (query q).val, filteredPredictableField times theta t ω))
      (Qt.restrict A) =
    Qt A • Measure.map (fun ω q => B ω (query q)-B ω s) Q := by
  obtain ⟨R,fine,start,index,hfine,hcover,hs,hq,horder⟩ :=
    exists_brownianFutureObservationRefinement hab times s query hquery
  have hAf : MeasurableSet[F (fine start)] A := by rw [hs]; exact hA
  have h := hB.finiteExponential_compensated_refined_future_nodeLaw times htimes theta htheta
    fine hfine.monotone hcover lambda start index horder A hAf
  simpa only [hs,hq] using h

end SqrtDiffusion.Diffusion
