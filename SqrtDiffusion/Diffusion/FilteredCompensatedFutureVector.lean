import SqrtDiffusion.Diffusion.FilteredCompensatedSuffixTests
import SqrtDiffusion.Diffusion.BrownianCompensatedInitialHistory

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
local notation "E" => EuclideanSpace ℝ ι

/-- Future cell vector with deterministic zero placeholders before start. -/
def filteredCompensatedFutureVector (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → EuclideanSpace ℝ ι) (lambda : ℝ) (start : Fin (N+1))
    (ω : Ω) (j : Fin N) : EuclideanSpace ℝ ι :=
  if j.val < start.val then 0 else filteredCompensatedIncrement (B := B) times theta lambda j ω

/-- Actual bounded product tests of the future vector retain the terminally
weighted raw-past multiplier, including its sign and possible zero integral. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_future_product 
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (f : Ω → ℝ)
    (hf : Measurable[F (times start)] f)
    (M : ℝ) (hM : ∀ ω, ‖f ω‖≤M)
    (φ : Fin N → EuclideanSpace ℝ ι → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    Integrable (fun ω => f ω * filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω *
      ∏ j, φ j (filteredCompensatedFutureVector (B := B) times theta lambda start ω j))
      Q ∧
    (∫ ω, f ω * filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω *
      ∏ j, φ j (filteredCompensatedFutureVector (B := B) times theta lambda start ω j)
      ∂Q) =
      (∫ ω, f ω * filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω
        ∂Q) *
      ∏ j, if j.val < start.val then φ j 0 else
        ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  let : IsProbabilityMeasure Q := hB.probability
  let prior := ∏ j : Fin N, if j.val < start.val then φ j 0 else 1
  have hp (q : Fin N → ℝ) : Fin.partialProd q (Fin.last N) = ∏ j, q j := by
    change (List.take N (List.ofFn q)).prod = _
    rw [show List.take N (List.ofFn q) = List.ofFn q by simp]
    exact List.prod_ofFn
  have hv (ω : Ω) : (∏ j, φ j (filteredCompensatedFutureVector (B := B) times theta lambda start ω j)) =
      prior * filteredCompensatedTestSuffix (B := B) times theta lambda φ start (Fin.last N) ω := by
    dsimp only [prior,filteredCompensatedTestSuffix,filteredCompensatedTestPrefix]
    rw [hp,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < start.val <;> simp [filteredCompensatedFutureVector,hj]
  have hq : prior * Fin.partialProd (fun j => if j.val < start.val then (1 : ℝ) else
      ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian (EuclideanSpace ℝ ι))
      (Fin.last N) = ∏ j, if j.val < start.val then φ j 0 else
      ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian (EuclideanSpace ℝ ι) := by
    dsimp only [prior]
    rw [hp,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < start.val <;> simp [hj]
  have h := hB.finiteExponential_compensated_suffix_product times htimes theta htheta
    lambda start (Fin.last N) f hf M hM φ hφ C hC
  have he : (fun ω => f ω * filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω *
      ∏ j, φ j (filteredCompensatedFutureVector (B := B) times theta lambda start ω j)) =
      (fun ω => prior * (f ω * filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω *
        filteredCompensatedTestSuffix (B := B) times theta lambda φ start (Fin.last N) ω)) := by
    funext ω
    rw [hv]
    ring
  rw [he]
  refine ⟨h.1.const_mul prior, ?_⟩
  rw [integral_const_mul,h.2,← hq]
  ring


/-- Restricted future-vector tests retain Qt(A), including Qt(A)=0. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_future_restrict_product 
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (A : Set Ω)
    (hA : MeasurableSet[F (times start)] A)
    (φ : Fin N → EuclideanSpace ℝ ι → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    let Qt := Q.withDensity (fun ω => ENNReal.ofReal
      (filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω))
    (∫ ω, ∏ j, φ j (filteredCompensatedFutureVector (B := B) times theta lambda start ω j)
      ∂Qt.restrict A) = Qt.real A *
      ∏ j, if j.val < start.val then φ j 0 else
        ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  let : IsProbabilityMeasure Q := hB.probability
  let P := Q
  let Z := filteredPredictableExponential (B := B) times theta lambda (Fin.last N)
  let Qt := P.withDensity (fun ω => ENNReal.ofReal (Z ω))
  have hAg : MeasurableSet A := F.le _ _ hA
  have hZ : Measurable Z := (measurable_filteredPredictableExponential_at times htimes theta htheta hB
    lambda (Fin.last N)).mono (F.le _) le_rfl
  have hn (ω : Ω) : 0≤Z ω := by dsimp [Z,filteredPredictableExponential]; positivity
  have hm : (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * Z ω ∂P) = Qt.real A := by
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
      _ = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂Qt := hd.symm
      _ = Qt.real A := by rw [integral_indicator_const (1 : ℝ) hAg]; simp
  change (∫ ω, ∏ j, φ j (filteredCompensatedFutureVector (B := B) times theta lambda start ω j)
      ∂Qt.restrict A) = Qt.real A * _
  rw [← integral_indicator hAg]
  rw [integral_withDensity_eq_integral_toReal_smul hZ.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  have he := (hB.finiteExponential_compensated_future_product times htimes theta htheta
    lambda start (A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA)
    1 (fun ω => by by_cases hx : ω∈A <;> simp [hx]) φ hφ C hC).2
  change (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * Z ω *
    ∏ j, φ j (filteredCompensatedFutureVector (B := B) times theta lambda start ω j) ∂P) = _ at he
  rw [hm] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hx : ω∈A <;> simp [hx]

/-- The raw-past restricted future-vector law is Qt(A) times the UNRESTRICTED
original Brownian future-vector law. No positive-mass division is used. -/
theorem IsFilteredBrownianPath.finiteExponential_compensated_future_vectorLaw 
    (hB : IsFilteredBrownianPath hab F Q B)
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))
    (lambda : ℝ) (start : Fin (N+1)) (A : Set Ω)
    (hA : MeasurableSet[F (times start)] A) :
    let P := Q
    let Qt := P.withDensity (fun ω => ENNReal.ofReal
      (filteredPredictableExponential (B := B) times theta lambda (Fin.last N) ω))
    Measure.map (filteredCompensatedFutureVector (B := B) times theta lambda start) (Qt.restrict A) =
      Qt A • Measure.map (fun (ω : Ω) (j : Fin N) => if j.val < start.val then 0 else
        filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω) P := by
  classical
  let : IsProbabilityMeasure Q := hB.probability
  let P := Q
  let Qt := fun r : ℝ => P.withDensity (fun ω => ENNReal.ofReal
    (filteredPredictableExponential (B := B) times theta r (Fin.last N) ω))
  let V := fun r : ℝ => filteredCompensatedFutureVector (B := B) times theta r start
  have hQ (r : ℝ) : IsProbabilityMeasure (Qt r) := by
    constructor
    change P.withDensity _ univ = 1
    have hm := hB.finiteExponential_mass times htimes theta htheta r (Fin.last N)
    have hn (ω : Ω) : 0≤filteredPredictableExponential (B := B) times theta r (Fin.last N) ω := by
      unfold filteredPredictableExponential; positivity
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hm.1 (Filter.Eventually.of_forall hn)]
    simp only [hm.2,ENNReal.ofReal_one]
  have hV (r : ℝ) : Measurable (V r) := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j.val < start.val
    · simpa only [V,filteredCompensatedFutureVector,hj,ite_true] using
        (measurable_const : Measurable (fun _ : Ω => (0 : E)))
    · simpa only [V,filteredCompensatedFutureVector,hj,ite_false] using
        (measurable_filteredCompensatedIncrement_at hB times htimes theta htheta r j).mono
          (F.le _) le_rfl
  have hzero : Qt 0 = P := by simp [Qt, filteredPredictableExponential]
  let := hQ lambda
  have : IsFiniteMeasure ((Qt lambda A) • Measure.map (V 0) P) :=
    (Measure.map (V 0) P).smul_finite (measure_ne_top _ _)
  have he : Measure.map (V lambda) ((Qt lambda).restrict A) =
      (Qt lambda A) • Measure.map (V 0) P := by
    apply finiteMeasure_eq_of_bounded_product_tests
    intro φ hφ C hC
    have hg : Measurable (fun x : Fin N → E => ∏ j, φ j (x j)) := by fun_prop
    rw [integral_smul_measure,integral_map (hV lambda).aemeasurable hg.aestronglyMeasurable,
      integral_map (hV 0).aemeasurable hg.aestronglyMeasurable]
    simp only [smul_eq_mul]
    have hl := hB.finiteExponential_compensated_future_restrict_product times htimes
      theta htheta lambda start A hA φ hφ C hC
    have hr := hB.finiteExponential_compensated_future_restrict_product times htimes
      theta htheta 0 start univ MeasurableSet.univ φ hφ C hC
    change (∫ ω, ∏ j, φ j (V 0 ω j) ∂(Qt 0).restrict univ) = (Qt 0).real univ * _ at hr
    rw [hzero,Measure.restrict_univ,probReal_univ,one_mul] at hr
    change (∫ ω, ∏ j, φ j (V lambda ω j) ∂(Qt lambda).restrict A) = (Qt lambda).real A * _ at hl
    exact hl.trans (congrArg ((Qt lambda).real A * ·) hr.symm)
  have hv0 : V 0 = (fun (ω : Ω) (j : Fin N) => if j.val < start.val then 0 else
      filteredDriverIncrement (B := B) (times j.castSucc) (times j.succ) ω) := by
    funext ω j
    simp [V,filteredCompensatedFutureVector,filteredCompensatedIncrement]
  rw [hv0] at he
  exact he


omit [MeasurableSpace Ω] in
/-- At the terminal start index every coordinate is a literal zero placeholder. -/
theorem filteredCompensatedFutureVector_last
    (times : Fin (N+1) → Icc a b) (theta : Fin N → Ω → EuclideanSpace ℝ ι) (lambda : ℝ) (ω : Ω) :
    filteredCompensatedFutureVector (B := B) times theta lambda (Fin.last N) ω = 0 := by
  funext j
  simp [filteredCompensatedFutureVector,j.isLt]


end SqrtDiffusion.Diffusion
