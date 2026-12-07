import SqrtDiffusion.Diffusion.BrownianCompensatedFutureAggregation

/-! Arbitrary deterministic future observations, restricted by the original raw
past event, under the actual finite-array terminal density. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N M : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- Insert the actual start and every future query into a covering grid.
Queries can be unordered, repeated or empty; their index order is proved. -/
theorem exists_brownianFutureObservationRefinement (hab : a≤b)
    (times : Fin (N+1) → Icc a b) (s : Icc a b)
    (query : Fin M → Icc a b) (hquery : ∀ q, s≤query q) :
    ∃ R : ℕ, ∃ fine : Fin (R+1) → Icc a b, ∃ start : Fin (R+1),
      ∃ index : Fin M → Fin (R+1), StrictMono fine ∧
      Set.range times ⊆ Set.range fine ∧ fine start = s ∧
      (∀ q, fine (index q) = query q) ∧ ∀ q, start ≤ index q := by
  classical
  let observations : Fin (M+1) → Icc a b := Fin.cases s query
  obtain ⟨R,fine,index,hfine,hcover,_hfirst,hindex⟩ :=
    exists_brownianObservationRefinement hab times observations
  have hs : fine (index 0) = s := by simpa [observations] using hindex 0
  have hq (q : Fin M) : fine (index q.succ) = query q := by
    simpa [observations] using hindex q.succ
  refine ⟨R,fine,index 0,fun q => index q.succ,hfine,hcover,hs,hq,?_⟩
  intro q
  apply hfine.le_iff_le.mp
  rw [hs,hq]
  exact hquery q

/-- Finite future observations are independent of the original raw past under
the actual finite-array tilted law. The event mass is Q(A), including zero mass. -/
theorem brownianPredictableExponential_compensated_future_observationLaw [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (s : Icc a b) (query : Fin M → Icc a b)
    (hquery : ∀ q, s≤query q) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab s] A) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Q := P.withDensity (fun ω => ENNReal.ofReal
      (brownianPredictableExponential times theta lambda (Fin.last N) ω))
    Measure.map (fun ω q => brownianValue (query q) ω - brownianValue s ω -
      lambda • (∫ t in Icc s.val (query q).val, brownianPredictableField times theta t ω))
      (Q.restrict A) =
    Q A • Measure.map (fun ω q => brownianValue (query q) ω - brownianValue s ω) P := by
  obtain ⟨R,fine,start,index,hfine,hcover,hs,hq,horder⟩ :=
    exists_brownianFutureObservationRefinement hab times s query hquery
  have hAf : MeasurableSet[brownianHistoryFiltration hab (fine start)] A := by
    rw [hs]
    exact hA
  have h := brownianPredictableExponential_compensated_refined_future_nodeLaw hab μ times htimes
    theta htheta fine hfine.monotone hcover lambda start index horder A hAf
  simpa only [hs,hq] using h

end SqrtDiffusion.Diffusion
