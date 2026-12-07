import SqrtDiffusion.Diffusion.FilteredCompensatedRefinement
import SqrtDiffusion.Diffusion.BrownianCompensatedFutureAggregation

/-! Actual cumulative future observations on the arbitrary original filtered
space. Old carrier algebra is reused only pointwise. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι

omit [MeasurableSpace Ω] in
/-- Pure finite telescoping is specialized at coefficient values and the actual
path; this makes no measurability or representation claim. -/
theorem filteredCompensatedFutureVector_prefix_eq_integral
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι) (lambda : ℝ) (start k : Fin (N+1))
    (hsk : start ≤ k) (ω : Ω) :
    (∑ j : Fin N, if j.val < k.val then
      filteredCompensatedFutureVector (B := B) times theta lambda start ω j else 0) =
      B ω (times k)-B ω (times start)-
        lambda • (∫ t in Icc (times start).val (times k).val,
          filteredPredictableField times theta t ω) := by
  exact brownianCompensatedFutureVector_prefix_eq_integral times htimes
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1) lambda start k hsk (ω,B ω)

/-- Every measurable aggregation preserves the actual tilted event mass. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_future_aggregateLaw {Y : Type*} [MeasurableSpace Y]
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (A : Set Ω)
    (hA : MeasurableSet[F (times start)] A)
    (T : (Fin N → EuclideanSpace ℝ ι) → Y) (hT : Measurable T) :
    let P := Q
    let Qt := P.withDensity (fun ω => ENNReal.ofReal
      (filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω))
    Measure.map (fun ω => T (filteredCompensatedFutureVector (B := B) times theta lambda start ω))
      (Qt.restrict A) = Qt A • Measure.map (fun ω => T (fun j : Fin N =>
        if j.val < start.val then 0 else filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω)) P := by
  classical
  let : IsProbabilityMeasure Q := hB.probability
  have hV (r : ℝ) : Measurable (filteredCompensatedFutureVector (B := B) times theta r start) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j.val < start.val
    · simpa only [filteredCompensatedFutureVector,hj,ite_true] using
        (measurable_const : Measurable (fun _ : Ω => (0 : E)))
    · simpa only [filteredCompensatedFutureVector,hj,ite_false] using
        (measurable_filteredCompensatedIncrement_at hB times htimes theta htheta r j).mono
          (F.le _) le_rfl
  have hdriver : Measurable (fun (ω : Ω) (j : Fin N) =>
      if j.val < start.val then 0 else filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω) := by
    have he : filteredCompensatedFutureVector (B := B) times theta 0 start =
        (fun (ω : Ω) (j : Fin N) => if j.val < start.val then 0 else
          filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω) := by
      funext ω j
      simp [filteredCompensatedFutureVector,filteredCompensatedIncrement]
    rw [← he]
    exact hV 0
  have hm := congrArg (Measure.map T)
    (hB.finiteExponential_compensated_future_vectorLaw times htimes theta htheta
      lambda start A hA)
  rw [Measure.map_smul _ hT.aemeasurable,Measure.map_map hT (hV lambda),Measure.map_map hT hdriver] at hm
  exact hm

/-- Joint future node observations, based at the actual selected start, with
literal start-to-query field integrals and the full raw-start event restriction. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_future_nodeLaw {L : ℕ} (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (query : Fin L → Fin (N+1))
    (hquery : ∀ q, start ≤ query q) (A : Set Ω)
    (hA : MeasurableSet[F (times start)] A) :
    let P := Q
    let Qt := P.withDensity (fun ω => ENNReal.ofReal
      (filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω))
    Measure.map (fun ω q => B ω (times (query q)) - B ω (times start) -
      lambda • (∫ t in Icc (times start).val (times (query q)).val,
        filteredPredictableField times theta t ω)) (Qt.restrict A) =
    Qt A • Measure.map (fun ω q => B ω (times (query q)) -
      B ω (times start)) P := by
  classical
  let : IsProbabilityMeasure Q := hB.probability
  let T := fun v : Fin N → EuclideanSpace ℝ ι => fun q : Fin L =>
    ∑ j : Fin N, if j.val < (query q).val then v j else 0
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro q
    apply Finset.measurable_sum
    intro j _
    by_cases hj : j.val < (query q).val <;> simp only [hj,ite_true,ite_false] <;> fun_prop
  have h := hB.finiteExponential_compensated_future_aggregateLaw times htimes
    theta htheta lambda start A hA T hT
  have hc : (fun ω => T (filteredCompensatedFutureVector (B := B) times theta lambda start ω)) =
      fun ω q => B ω (times (query q)) - B ω (times start) -
        lambda • (∫ t in Icc (times start).val (times (query q)).val,
          filteredPredictableField times theta t ω) := by
    funext ω q
    exact filteredCompensatedFutureVector_prefix_eq_integral (B := B) times htimes theta lambda start
      (query q) (hquery q) ω
  have hb : (fun (ω : Ω) => T (fun j : Fin N => if j.val < start.val then 0 else
      filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω)) =
      fun ω q => B ω (times (query q)) - B ω (times start) := by
    funext ω q
    simpa [T,filteredCompensatedFutureVector,filteredCompensatedIncrement] using
      filteredCompensatedFutureVector_prefix_eq_integral (B := B) times htimes theta 0 start
        (query q) (hquery q) ω
  rw [hc,hb] at h
  exact h

/-- Covering refinement retains both the original finite field and original
terminal density, including its tilted raw-history event mass. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_refined_future_nodeLaw {M L : ℕ} (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ)
    (start : Fin (M+1)) (query : Fin L → Fin (M+1)) (hquery : ∀ q, start ≤ query q)
    (A : Set Ω) (hA : MeasurableSet[F (fine start)] A) :
    let P := Q
    let Qt := P.withDensity (fun ω => ENNReal.ofReal
      (filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω))
    Measure.map (fun ω q => B ω (fine (query q)) - B ω (fine start) -
      lambda • (∫ t in Icc (fine start).val (fine (query q)).val,
        filteredPredictableField times theta t ω)) (Qt.restrict A) =
    Qt A • Measure.map (fun ω q => B ω (fine (query q)) -
      B ω (fine start)) P := by
  have h := hB.finiteExponential_compensated_future_nodeLaw fine hfine
    (filteredRefinedCoefficients times theta fine)
    (measurable_filteredRefinedCoefficients_at times theta htheta fine)
    lambda start query hquery A hA
  rw [filteredPredictableExponential_refinement times htimes theta fine hfine hcover lambda,
    filteredPredictableField_refinement times htimes theta fine hfine hcover] at h
  exact h

end SqrtDiffusion.Diffusion
