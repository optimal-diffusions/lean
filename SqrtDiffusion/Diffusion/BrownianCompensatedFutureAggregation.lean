import SqrtDiffusion.Diffusion.BrownianCompensatedFutureVector

/-! Literal cumulative future observations under the actual terminal density. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- Exact field integral between ordered grid nodes, including repeated nodes. -/
theorem integral_brownianPredictableField_between_nodes
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (start k : Fin (N+1)) (hsk : start ≤ k) (ω : Ω) :
    (∫ t in Icc (times start).val (times k).val, brownianPredictableField times theta t ω) =
      (∫ t in Icc a (times k).val, brownianPredictableField times theta t ω) -
      (∫ t in Icc a (times start).val, brownianPredictableField times theta t ω) := by
  classical
  rw [integral_brownianPredictableField_clipped,
    integral_brownianPredictableField_prefix times htimes theta k,
    integral_brownianPredictableField_prefix times htimes theta start, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hs : j.val < start.val
  · have hk : j.val < k.val := lt_of_lt_of_le hs hsk
    have hr : (times j.succ).val ≤ (times start).val := htimes hs
    have hz : min (times j.succ).val (times k).val -
        max (times j.castSucc).val (times start).val ≤ 0 := by
      exact sub_nonpos.mpr ((min_le_left _ _).trans (hr.trans (le_max_right _ _)))
    simp [hs,hk,max_eq_right hz]
  · by_cases hk : j.val < k.val
    · have hl : (times start).val ≤ (times j.castSucc).val := htimes (Nat.le_of_not_gt hs)
      have hr : (times j.succ).val ≤ (times k).val := htimes hk
      have hc : (times j.castSucc).val ≤ (times j.succ).val := htimes (Nat.le_succ _)
      simp [hs,hk,max_eq_left hl,min_eq_left hr,max_eq_left (sub_nonneg.mpr hc)]
    · have hr : (times k).val ≤ (times j.castSucc).val := htimes (Nat.le_of_not_gt hk)
      have hz : min (times j.succ).val (times k).val -
          max (times j.castSucc).val (times start).val ≤ 0 := by
        exact sub_nonpos.mpr ((min_le_right _ _).trans (hr.trans (le_max_left _ _)))
      simp [hs,hk,max_eq_right hz]

/-- A cumulative future vector is the actual compensated increment from its
selected start, with the literal field integral over that future interval. -/
theorem brownianCompensatedFutureVector_prefix_eq_integral
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (lambda : ℝ) (start k : Fin (N+1))
    (hsk : start ≤ k) (ω : Ω) :
    (∑ j : Fin N, if j.val < k.val then
      brownianCompensatedFutureVector times theta lambda start ω j else 0) =
      brownianValue (times k) ω - brownianValue (times start) ω -
        lambda • (∫ t in Icc (times start).val (times k).val,
          brownianPredictableField times theta t ω) := by
  classical
  have he : (∑ j : Fin N, if j.val < k.val then
      brownianCompensatedFutureVector times theta lambda start ω j else 0) =
      (∑ j : Fin N, if j.val < k.val then brownianCompensatedIncrement times theta lambda j ω else 0) -
      (∑ j : Fin N, if j.val < start.val then brownianCompensatedIncrement times theta lambda j ω else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hs : j.val < start.val
    · have hk : j.val < k.val := lt_of_lt_of_le hs hsk
      simp [brownianCompensatedFutureVector,hs,hk]
    · simp [brownianCompensatedFutureVector,hs]
  rw [he, brownianCompensatedIncrement_prefix_eq_integral times htimes theta lambda k,
    brownianCompensatedIncrement_prefix_eq_integral times htimes theta lambda start,
    integral_brownianPredictableField_between_nodes times htimes theta start k hsk,
    smul_sub]
  abel

/-- Every measurable aggregation preserves the actual tilted event mass. -/
theorem brownianPredictableExponential_compensated_future_aggregateLaw [MeasurableSpace H]
    {Y : Type*} [MeasurableSpace Y]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (times start)] A)
    (T : (Fin N → E) → Y) (hT : Measurable T) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Q := P.withDensity (fun ω => ENNReal.ofReal
      (brownianPredictableExponential times theta lambda (Fin.last N) ω))
    Measure.map (fun ω => T (brownianCompensatedFutureVector times theta lambda start ω))
      (Q.restrict A) = Q A • Measure.map (fun ω => T (fun j : Fin N =>
        if j.val < start.val then 0 else brownianIncrement (times j.castSucc) (times j.succ) ω)) P := by
  classical
  have hV (r : ℝ) : Measurable (brownianCompensatedFutureVector times theta r start) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j.val < start.val
    · simpa only [brownianCompensatedFutureVector,hj,ite_true] using
        (measurable_const : Measurable (fun _ : Ω => (0 : E)))
    · simpa only [brownianCompensatedFutureVector,hj,ite_false] using
        (measurable_brownianCompensatedIncrement_at hab times htimes theta htheta r j).mono
          ((brownianHistoryFiltration hab).le _) le_rfl
  have hB : Measurable (fun (ω : Ω) (j : Fin N) =>
      if j.val < start.val then 0 else brownianIncrement (times j.castSucc) (times j.succ) ω) := by
    have he : brownianCompensatedFutureVector times theta 0 start =
        (fun (ω : Ω) (j : Fin N) => if j.val < start.val then 0 else
          brownianIncrement (times j.castSucc) (times j.succ) ω) := by
      funext ω j
      simp [brownianCompensatedFutureVector,brownianCompensatedIncrement]
    rw [← he]
    exact hV 0
  have hm := congrArg (Measure.map T)
    (brownianPredictableExponential_compensated_future_vectorLaw hab μ times htimes theta htheta
      lambda start A hA)
  rw [Measure.map_smul _ hT.aemeasurable,Measure.map_map hT (hV lambda),Measure.map_map hT hB] at hm
  exact hm

/-- Joint future node observations, based at the actual selected start, with
literal start-to-query field integrals and the full raw-start event restriction. -/
theorem brownianPredictableExponential_compensated_future_nodeLaw [MeasurableSpace H]
    {L : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (query : Fin L → Fin (N+1))
    (hquery : ∀ q, start ≤ query q) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (times start)] A) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Q := P.withDensity (fun ω => ENNReal.ofReal
      (brownianPredictableExponential times theta lambda (Fin.last N) ω))
    Measure.map (fun ω q => brownianValue (times (query q)) ω - brownianValue (times start) ω -
      lambda • (∫ t in Icc (times start).val (times (query q)).val,
        brownianPredictableField times theta t ω)) (Q.restrict A) =
    Q A • Measure.map (fun ω q => brownianValue (times (query q)) ω -
      brownianValue (times start) ω) P := by
  classical
  let T := fun v : Fin N → E => fun q : Fin L =>
    ∑ j : Fin N, if j.val < (query q).val then v j else 0
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro q
    apply Finset.measurable_sum
    intro j _
    by_cases hj : j.val < (query q).val <;> simp only [hj,ite_true,ite_false] <;> fun_prop
  have h := brownianPredictableExponential_compensated_future_aggregateLaw hab μ times htimes
    theta htheta lambda start A hA T hT
  have hc : (fun ω => T (brownianCompensatedFutureVector times theta lambda start ω)) =
      fun ω q => brownianValue (times (query q)) ω - brownianValue (times start) ω -
        lambda • (∫ t in Icc (times start).val (times (query q)).val,
          brownianPredictableField times theta t ω) := by
    funext ω q
    exact brownianCompensatedFutureVector_prefix_eq_integral times htimes theta lambda start
      (query q) (hquery q) ω
  have hb : (fun (ω : Ω) => T (fun j : Fin N => if j.val < start.val then 0 else
      brownianIncrement (times j.castSucc) (times j.succ) ω)) =
      fun ω q => brownianValue (times (query q)) ω - brownianValue (times start) ω := by
    funext ω q
    simpa [T,brownianCompensatedFutureVector,brownianCompensatedIncrement] using
      brownianCompensatedFutureVector_prefix_eq_integral times htimes theta 0 start
        (query q) (hquery q) ω
  rw [hc,hb] at h
  exact h

/-- Covering refinement retains both the original finite field and original
terminal density, including its tilted raw-history event mass. -/
theorem brownianPredictableExponential_compensated_refined_future_nodeLaw [MeasurableSpace H]
    {M L : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ)
    (start : Fin (M+1)) (query : Fin L → Fin (M+1)) (hquery : ∀ q, start ≤ query q)
    (A : Set Ω) (hA : MeasurableSet[brownianHistoryFiltration hab (fine start)] A) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Q := P.withDensity (fun ω => ENNReal.ofReal
      (brownianPredictableExponential times theta lambda (Fin.last N) ω))
    Measure.map (fun ω q => brownianValue (fine (query q)) ω - brownianValue (fine start) ω -
      lambda • (∫ t in Icc (fine start).val (fine (query q)).val,
        brownianPredictableField times theta t ω)) (Q.restrict A) =
    Q A • Measure.map (fun ω q => brownianValue (fine (query q)) ω -
      brownianValue (fine start) ω) P := by
  have h := brownianPredictableExponential_compensated_future_nodeLaw hab μ fine hfine
    (brownianRefinedCoefficients times theta fine)
    (measurable_brownianRefinedCoefficients_at hab times theta htheta fine)
    lambda start query hquery A hA
  rw [brownianPredictableExponential_refinement times htimes theta fine hfine hcover lambda,
    brownianPredictableField_refinement times htimes theta fine hfine hcover] at h
  exact h

end SqrtDiffusion.Diffusion
