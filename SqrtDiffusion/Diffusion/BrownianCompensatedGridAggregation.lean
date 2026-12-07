import SqrtDiffusion.Diffusion.BrownianCompensatedVectorLaw
import SqrtDiffusion.Diffusion.BrownianFiniteFieldIntegral

/-! Deterministic cumulative aggregation of actual compensated cell vectors. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

private theorem finitePrefix_adjacent_sub {G : Type*} [AddCommGroup G]
    (B : Fin (N+1) → G) (k : Fin (N+1)) :
    (∑ j : Fin N, if j.val < k.val then B j.succ - B j.castSucc else 0) = B k - B 0 := by
  classical
  refine Fin.cases ?_ (fun j => ?_) k
  · simp
  · have hf : Finset.univ.filter (fun i : Fin N => i.val < j.succ.val) = Finset.Iic j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      change i.val < j.val+1 ↔ i.val ≤ j.val
      omega
    rw [← Finset.sum_filter, hf]
    exact Fin.sum_Iic_sub j B

/-- Cumulative compensated cells equal the literal Brownian difference minus
lambda times the actual finite-field integral, including repeated nodes. -/
theorem brownianCompensatedIncrement_prefix_eq_integral
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E) (lambda : ℝ) (k : Fin (N+1)) (ω : Ω) :
    (∑ j : Fin N, if j.val < k.val then brownianCompensatedIncrement times theta lambda j ω else 0) =
      brownianValue (times k) ω - brownianValue (times 0) ω -
        lambda • (∫ t in Icc a (times k).val, brownianPredictableField times theta t ω) := by
  classical
  have hterm (j : Fin N) :
      (if j.val < k.val then brownianCompensatedIncrement times theta lambda j ω else 0) =
      (if j.val < k.val then brownianValue (times j.succ) ω - brownianValue (times j.castSucc) ω else 0) -
      lambda • (if j.val < k.val then ((times j.succ).val-(times j.castSucc).val) • theta j ω else 0) := by
    by_cases h : j.val < k.val <;> simp [h, brownianCompensatedIncrement, brownianIncrement, mul_smul]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum,
    finitePrefix_adjacent_sub (fun j => brownianValue (times j) ω) k,
    ← integral_brownianPredictableField_prefix times htimes theta k ω]

/-- Every measurable deterministic aggregation of compensated cell vectors has
its actual unweighted Brownian-cell counterpart, by comparing tilt lambda to zero. -/
theorem brownianPredictableExponential_compensated_aggregateLaw [MeasurableSpace H]
    {Y : Type*} [MeasurableSpace Y]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (T : (Fin N → E) → Y) (hT : Measurable T) :
    Measure.map (fun ω => T (fun j => brownianCompensatedIncrement times theta lambda j ω))
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))) =
    Measure.map (fun ω => T (fun j => brownianIncrement (times j.castSucc) (times j.succ) ω))
      (μ.prod (vectorPathLaw hab ι)) := by
  have hX (l : ℝ) : Measurable (fun ω j => brownianCompensatedIncrement times theta l j ω) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_brownianCompensatedIncrement_at hab times htimes theta htheta l j).mono
      ((brownianHistoryFiltration hab).le _) le_rfl
  have he := (brownianPredictableExponential_compensated_vectorLaw hab μ times htimes theta htheta lambda).trans
    (brownianPredictableExponential_compensated_vectorLaw hab μ times htimes theta htheta 0).symm
  have hm := congrArg (Measure.map T) he
  rw [Measure.map_map hT (hX lambda), Measure.map_map hT (hX 0)] at hm
  simpa [Function.comp_def, brownianCompensatedIncrement] using hm

/-- Joint actual compensated evaluations at any finite family of original grid
nodes have the original Brownian-difference law. The actual initial node stays
explicit; there is no hidden first-node=a or zero-start premise. -/
theorem brownianPredictableExponential_compensated_nodeLaw [MeasurableSpace H]
    {M : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (query : Fin M → Fin (N+1)) :
    Measure.map (fun ω q => brownianValue (times (query q)) ω - brownianValue (times 0) ω -
      lambda • (∫ t in Icc a (times (query q)).val, brownianPredictableField times theta t ω))
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))) =
    Measure.map (fun ω q => brownianValue (times (query q)) ω - brownianValue (times 0) ω)
      (μ.prod (vectorPathLaw hab ι)) := by
  classical
  let T := fun v : Fin N → E => fun q : Fin M =>
    ∑ j : Fin N, if j.val < (query q).val then v j else 0
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro q
    apply Finset.measurable_sum
    intro j _
    by_cases hj : j.val < (query q).val <;> simp only [hj, ite_true, ite_false] <;> fun_prop
  have h := brownianPredictableExponential_compensated_aggregateLaw hab μ times htimes theta htheta lambda T hT
  have hc : (fun ω => T (fun j => brownianCompensatedIncrement times theta lambda j ω)) =
      fun ω q => brownianValue (times (query q)) ω - brownianValue (times 0) ω -
        lambda • (∫ t in Icc a (times (query q)).val, brownianPredictableField times theta t ω) := by
    funext ω q
    exact brownianCompensatedIncrement_prefix_eq_integral times htimes theta lambda (query q) ω
  have hb : (fun ω : Ω => T (fun j => brownianIncrement (times j.castSucc) (times j.succ) ω)) =
      fun ω q => brownianValue (times (query q)) ω - brownianValue (times 0) ω := by
    funext ω q
    exact finitePrefix_adjacent_sub (fun j => brownianValue (times j) ω) (query q)
  rw [hc, hb] at h
  exact h

/-- Deterministic query nodes on a covering refinement retain the ORIGINAL
finite field and terminal density while aggregating arbitrarily many fine cells.
The refined first-node baseline remains explicit. -/
theorem brownianPredictableExponential_compensated_refined_nodeLaw [MeasurableSpace H]
    {M L : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ)
    (query : Fin L → Fin (M+1)) :
    Measure.map (fun ω q => brownianValue (fine (query q)) ω - brownianValue (fine 0) ω -
      lambda • (∫ t in Icc a (fine (query q)).val, brownianPredictableField times theta t ω))
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))) =
    Measure.map (fun ω q => brownianValue (fine (query q)) ω - brownianValue (fine 0) ω)
      (μ.prod (vectorPathLaw hab ι)) := by
  have h := brownianPredictableExponential_compensated_nodeLaw hab μ fine hfine
    (brownianRefinedCoefficients times theta fine)
    (measurable_brownianRefinedCoefficients_at hab times theta htheta fine) lambda query
  rw [brownianPredictableExponential_refinement times htimes theta fine hfine hcover lambda,
    brownianPredictableField_refinement times htimes theta fine hfine hcover] at h
  exact h

end SqrtDiffusion.Diffusion
