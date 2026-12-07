import SqrtDiffusion.Diffusion.BrownianCompensatedSuffixTests
import SqrtDiffusion.Diffusion.BrownianCompensatedInitialHistory

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- Future cell vector with deterministic zero placeholders before start. -/
def brownianCompensatedFutureVector (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → E) (lambda : ℝ) (start : Fin (N+1))
    (ω : Ω) (j : Fin N) : E :=
  if j.val < start.val then 0 else brownianCompensatedIncrement times theta lambda j ω

/-- Actual bounded product tests of the future vector retain the terminally
weighted raw-past multiplier, including its sign and possible zero integral. -/
theorem brownianPredictableExponential_compensated_future_product [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (f : Ω → ℝ)
    (hf : Measurable[brownianHistoryFiltration hab (times start)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F)
    (φ : Fin N → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    Integrable (fun ω => f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      ∏ j, φ j (brownianCompensatedFutureVector times theta lambda start ω j))
      (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      ∏ j, φ j (brownianCompensatedFutureVector times theta lambda start ω j)
      ∂μ.prod (vectorPathLaw hab ι)) =
      (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω
        ∂μ.prod (vectorPathLaw hab ι)) *
      ∏ j, if j.val < start.val then φ j 0 else
        ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian E := by
  classical
  let prior := ∏ j : Fin N, if j.val < start.val then φ j 0 else 1
  have hp (q : Fin N → ℝ) : Fin.partialProd q (Fin.last N) = ∏ j, q j := by
    change (List.take N (List.ofFn q)).prod = _
    rw [show List.take N (List.ofFn q) = List.ofFn q by simp]
    exact List.prod_ofFn
  have hv (ω : Ω) : (∏ j, φ j (brownianCompensatedFutureVector times theta lambda start ω j)) =
      prior * brownianCompensatedTestSuffix times theta lambda φ start (Fin.last N) ω := by
    dsimp only [prior,brownianCompensatedTestSuffix,brownianCompensatedTestPrefix]
    rw [hp,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < start.val <;> simp [brownianCompensatedFutureVector,hj]
  have hq : prior * Fin.partialProd (fun j => if j.val < start.val then (1 : ℝ) else
      ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian E)
      (Fin.last N) = ∏ j, if j.val < start.val then φ j 0 else
      ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian E := by
    dsimp only [prior]
    rw [hp,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < start.val <;> simp [hj]
  have h := brownianPredictableExponential_compensated_suffix_product hab μ times htimes theta htheta
    lambda start (Fin.last N) f hf F hF φ hφ C hC
  have he : (fun ω => f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      ∏ j, φ j (brownianCompensatedFutureVector times theta lambda start ω j)) =
      (fun ω => prior * (f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
        brownianCompensatedTestSuffix times theta lambda φ start (Fin.last N) ω)) := by
    funext ω
    rw [hv]
    ring
  rw [he]
  refine ⟨h.1.const_mul prior, ?_⟩
  rw [integral_const_mul,h.2,← hq]
  ring


/-- Restricted future-vector tests retain Q(A), including Q(A)=0. -/
theorem brownianPredictableExponential_compensated_future_restrict_product [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (times start)] A)
    (φ : Fin N → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    let Q := (μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
      (brownianPredictableExponential times theta lambda (Fin.last N) ω))
    (∫ ω, ∏ j, φ j (brownianCompensatedFutureVector times theta lambda start ω j)
      ∂Q.restrict A) = Q.real A *
      ∏ j, if j.val < start.val then φ j 0 else
        ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian E := by
  classical
  let P := μ.prod (vectorPathLaw hab ι)
  let Z := brownianPredictableExponential times theta lambda (Fin.last N)
  let Q := P.withDensity (fun ω => ENNReal.ofReal (Z ω))
  have hAg : MeasurableSet A := (brownianHistoryFiltration hab).le _ _ hA
  have hZ : Measurable Z := (measurable_brownianPredictableExponential_at hab times htimes theta htheta
    lambda (Fin.last N)).mono ((brownianHistoryFiltration hab).le _) le_rfl
  have hn (ω : Ω) : 0≤Z ω := by dsimp [Z,brownianPredictableExponential]; positivity
  have hm : (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * Z ω ∂P) = Q.real A := by
    have hd := integral_withDensity_eq_integral_toReal_smul (μ := P) hZ.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (A.indicator (fun _ => (1 : ℝ)))
    simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul] at hd
    calc
      (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * Z ω ∂P) =
          ∫ ω, Z ω * A.indicator (fun _ => (1 : ℝ)) ω ∂P := by
            apply integral_congr_ae
            filter_upwards [] with ω
            ring
      _ = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂Q := hd.symm
      _ = Q.real A := by rw [integral_indicator_const (1 : ℝ) hAg]; simp
  change (∫ ω, ∏ j, φ j (brownianCompensatedFutureVector times theta lambda start ω j)
      ∂Q.restrict A) = Q.real A * _
  rw [← integral_indicator hAg]
  rw [integral_withDensity_eq_integral_toReal_smul hZ.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  have he := (brownianPredictableExponential_compensated_future_product hab μ times htimes theta htheta
    lambda start (A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA)
    1 (fun ω => by by_cases hx : ω∈A <;> simp [hx]) φ hφ C hC).2
  change (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * Z ω *
    ∏ j, φ j (brownianCompensatedFutureVector times theta lambda start ω j) ∂P) = _ at he
  rw [hm] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hx : ω∈A <;> simp [hx]

/-- The raw-past restricted future-vector law is Q(A) times the UNRESTRICTED
original Brownian future-vector law. No positive-mass division is used. -/
theorem brownianPredictableExponential_compensated_future_vectorLaw [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (times start)] A) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Q := P.withDensity (fun ω => ENNReal.ofReal
      (brownianPredictableExponential times theta lambda (Fin.last N) ω))
    Measure.map (brownianCompensatedFutureVector times theta lambda start) (Q.restrict A) =
      Q A • Measure.map (fun (ω : Ω) (j : Fin N) => if j.val < start.val then 0 else
        brownianIncrement (times j.castSucc) (times j.succ) ω) P := by
  classical
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := fun r : ℝ => P.withDensity (fun ω => ENNReal.ofReal
    (brownianPredictableExponential times theta r (Fin.last N) ω))
  let V := fun r : ℝ => brownianCompensatedFutureVector times theta r start
  have hQ (r : ℝ) : IsProbabilityMeasure (Q r) := by
    constructor
    change P.withDensity _ univ = 1
    have hm := brownianPredictableExponential_mass hab μ times htimes theta htheta r (Fin.last N)
    have hn (ω : Ω) : 0≤brownianPredictableExponential times theta r (Fin.last N) ω := by
      unfold brownianPredictableExponential; positivity
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hm.1 (Filter.Eventually.of_forall hn)]
    simp only [hm.2,ENNReal.ofReal_one]
  have hV (r : ℝ) : Measurable (V r) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j.val < start.val
    · simpa only [V,brownianCompensatedFutureVector,hj,ite_true] using
        (measurable_const : Measurable (fun _ : Ω => (0 : E)))
    · simpa only [V,brownianCompensatedFutureVector,hj,ite_false] using
        (measurable_brownianCompensatedIncrement_at hab times htimes theta htheta r j).mono
          ((brownianHistoryFiltration hab).le _) le_rfl
  have hzero : Q 0 = P := by simp [Q]
  let := hQ lambda
  have : IsFiniteMeasure ((Q lambda A) • Measure.map (V 0) P) :=
    (Measure.map (V 0) P).smul_finite (measure_ne_top _ _)
  have he : Measure.map (V lambda) ((Q lambda).restrict A) =
      (Q lambda A) • Measure.map (V 0) P := by
    apply finiteMeasure_eq_of_bounded_product_tests
    intro φ hφ C hC
    have hg : Measurable (fun x : Fin N → E => ∏ j, φ j (x j)) := by fun_prop
    rw [integral_smul_measure,integral_map (hV lambda).aemeasurable hg.aestronglyMeasurable,
      integral_map (hV 0).aemeasurable hg.aestronglyMeasurable]
    simp only [smul_eq_mul]
    have hl := brownianPredictableExponential_compensated_future_restrict_product hab μ times htimes
      theta htheta lambda start A hA φ hφ C hC
    have hr := brownianPredictableExponential_compensated_future_restrict_product hab μ times htimes
      theta htheta 0 start univ MeasurableSet.univ φ hφ C hC
    change (∫ ω, ∏ j, φ j (V 0 ω j) ∂(Q 0).restrict univ) = (Q 0).real univ * _ at hr
    rw [hzero,Measure.restrict_univ,probReal_univ,one_mul] at hr
    change (∫ ω, ∏ j, φ j (V lambda ω j) ∂(Q lambda).restrict A) = (Q lambda).real A * _ at hl
    exact hl.trans (congrArg ((Q lambda).real A * ·) hr.symm)
  have hv0 : V 0 = (fun (ω : Ω) (j : Fin N) => if j.val < start.val then 0 else
      brownianIncrement (times j.castSucc) (times j.succ) ω) := by
    funext ω j
    simp [V,brownianCompensatedFutureVector,brownianCompensatedIncrement]
  rw [hv0] at he
  exact he


/-- At the terminal start index every coordinate is a literal zero placeholder. -/
theorem brownianCompensatedFutureVector_last
    (times : Fin (N+1) → Icc a b) (theta : Fin N → Ω → E) (lambda : ℝ) (ω : Ω) :
    brownianCompensatedFutureVector times theta lambda (Fin.last N) ω = 0 := by
  funext j
  simp [brownianCompensatedFutureVector,j.isLt]

/-- Future-vector independence on a covering refinement uses the original
terminal density and its original event mass Q(A). -/
theorem brownianPredictableExponential_compensated_refined_future_vectorLaw [MeasurableSpace H]
    {M : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ)
    (start : Fin (M+1)) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (fine start)] A) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Q := P.withDensity (fun ω => ENNReal.ofReal
      (brownianPredictableExponential times theta lambda (Fin.last N) ω))
    Measure.map (brownianCompensatedFutureVector fine
      (brownianRefinedCoefficients times theta fine) lambda start) (Q.restrict A) =
      Q A • Measure.map (fun (ω : Ω) (j : Fin M) => if j.val < start.val then 0 else
        brownianIncrement (fine j.castSucc) (fine j.succ) ω) P := by
  have h := brownianPredictableExponential_compensated_future_vectorLaw hab μ fine hfine
    (brownianRefinedCoefficients times theta fine)
    (measurable_brownianRefinedCoefficients_at hab times theta htheta fine)
    lambda start A hA
  simpa only [brownianPredictableExponential_refinement times htimes theta fine hfine hcover lambda] using h

end SqrtDiffusion.Diffusion
