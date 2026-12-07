import SqrtDiffusion.Diffusion.BrownianCompensatedObservationLaw

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian

/-- Finite measures on a finite product are determined by their measurable boxes.
No normalization or nonzero-mass assumption is used. -/
theorem finiteMeasure_eq_of_pi_rectangles
    {I : Type*} [Fintype I] {E : I → Type*} [∀ i, MeasurableSpace (E i)]
    {μ ν : Measure (∀ i, E i)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : ∀ i, Set (E i), (∀ i, MeasurableSet (s i)) →
      μ (univ.pi s) = ν (univ.pi s)) : μ = ν := by
  have hu : μ univ = ν univ := by simpa using h (fun _ => univ) (fun _ => MeasurableSet.univ)
  ext s hs
  refine MeasurableSpace.induction_on_inter generateFrom_pi.symm isPiSystem_pi
    (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨t, ht, rfl⟩
    exact h t (fun i => ht i (mem_univ i))
  · intro t ht he
    simp_rw [measure_compl ht (measure_ne_top _ _), he, hu]
  · intro f hd hf he
    simp_rw [measure_iUnion hd hf, he]

/-- Bounded product tests compare two finite laws, including zero measures. -/
theorem finiteMeasure_eq_of_bounded_product_tests
    {I E : Type*} [Fintype I] [MeasurableSpace E]
    (μ ν : Measure (I → E)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (φ : I → E → ℝ), (∀ i, Measurable (φ i)) →
      ∀ (C : I → ℝ), (∀ i x, ‖φ i x‖ ≤ C i) →
      (∫ x, ∏ i, φ i (x i) ∂μ) = ∫ x, ∏ i, φ i (x i) ∂ν) : μ = ν := by
  classical
  apply finiteMeasure_eq_of_pi_rectangles
  intro s hs
  have hm := MeasurableSet.univ_pi hs
  have hφ (i : I) : Measurable ((s i).indicator (fun _ : E => (1 : ℝ))) :=
    measurable_const.indicator (hs i)
  have hb (i : I) (x : E) : ‖(s i).indicator (fun _ : E => (1 : ℝ)) x‖ ≤ 1 := by
    by_cases hx : x ∈ s i <;> simp [hx]
  have hid (x : I → E) :
      (∏ i, (s i).indicator (fun _ : E => (1 : ℝ)) (x i)) =
        (univ.pi s).indicator (fun _ => (1 : ℝ)) x := by
    simp only [Set.indicator, Finset.prod_boole, Finset.mem_univ, forall_true_left,
      mem_univ_pi]
  have he := h (fun i => (s i).indicator (fun _ => (1 : ℝ))) hφ (fun _ => 1) hb
  simp_rw [hid, integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one] at he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he


variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- The initial-history multiplier has its original expectation under every
finite terminal tilt. This includes null initial events. -/
theorem brownianPredictableExponential_compensated_product_initial
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (f : Ω → ℝ)
    (hf : Measurable[brownianHistoryFiltration hab (times 0)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F)
    (φ : Fin N → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      ∏ j, φ j (brownianCompensatedIncrement times theta lambda j ω)
      ∂μ.prod (vectorPathLaw hab ι)) =
    (∫ ω, f ω ∂μ.prod (vectorPathLaw hab ι)) *
      ∏ j, ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
        ∂stdGaussian E := by
  classical
  have hp (q : Fin N → ℝ) : Fin.partialProd q (Fin.last N) = ∏ j, q j := by
    change (List.take N (List.ofFn q)).prod = _
    rw [show List.take N (List.ofFn q) = List.ofFn q by simp]
    exact List.prod_ofFn
  have hw := (brownianPredictableExponential_weighted_prefix hab μ times htimes theta htheta
    lambda 0 (Fin.last N) (Fin.zero_le _) f hf F hF).2
  simp only [brownianPredictableExponential_zero, mul_one] at hw
  have he := (brownianPredictableExponential_compensated_product hab μ times htimes theta htheta
    lambda f hf F hF φ hφ C hC (Fin.last N)).2
  simpa only [brownianCompensatedTestPrefix, hp, hw] using he


/-- Initial-event restricted product tests, with the literal terminal density. -/
theorem brownianPredictableExponential_compensated_restrict_product
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (times 0)] A)
    (φ : Fin N → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) :
    (∫ ω, ∏ j, φ j (brownianCompensatedIncrement times theta lambda j ω)
      ∂((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))).restrict A) =
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂μ.prod (vectorPathLaw hab ι)) *
      ∏ j, ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
        ∂stdGaussian E := by
  classical
  have hAg : MeasurableSet A := (brownianHistoryFiltration hab).le _ _ hA
  have hZ := (measurable_brownianPredictableExponential_at hab times htimes theta htheta
    lambda (Fin.last N)).mono ((brownianHistoryFiltration hab).le _) le_rfl
  have hn (ω : Ω) : 0 ≤ brownianPredictableExponential times theta lambda (Fin.last N) ω := by
    unfold brownianPredictableExponential; positivity
  rw [← integral_indicator hAg]
  rw [integral_withDensity_eq_integral_toReal_smul hZ.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  have he := brownianPredictableExponential_compensated_product_initial hab μ times htimes
    theta htheta lambda (A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA)
    1 (fun ω => by by_cases hx : ω∈A <;> simp [hx]) φ hφ C hC
  rw [← he]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hx : ω∈A <;> simp [hx]

/-- Full raw initial-history events may be retained in the finite vector law.
Both sides are finite restricted measures, so null events require no exception. -/
theorem brownianPredictableExponential_compensated_restricted_vectorLaw
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (times 0)] A) :
    Measure.map (fun ω j => brownianCompensatedIncrement times theta lambda j ω)
      (((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))).restrict A) =
    Measure.map (fun ω j => brownianIncrement (times j.castSucc) (times j.succ) ω)
      ((μ.prod (vectorPathLaw hab ι)).restrict A) := by
  classical
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := fun r : ℝ => P.withDensity (fun ω => ENNReal.ofReal
    (brownianPredictableExponential times theta r (Fin.last N) ω))
  let X := fun r : ℝ => fun ω j => brownianCompensatedIncrement times theta r j ω
  have hQ (r : ℝ) : IsProbabilityMeasure (Q r) := by
    constructor
    change P.withDensity _ univ = 1
    have hm := brownianPredictableExponential_mass hab μ times htimes theta htheta r (Fin.last N)
    have hn (ω : Ω) : 0≤brownianPredictableExponential times theta r (Fin.last N) ω := by
      unfold brownianPredictableExponential; positivity
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hm.1 (Filter.Eventually.of_forall hn)]
    simp only [hm.2, ENNReal.ofReal_one]
  have hX (r : ℝ) : Measurable (X r) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_brownianCompensatedIncrement_at hab times htimes theta htheta r j).mono
      ((brownianHistoryFiltration hab).le _) le_rfl
  have he : Measure.map (X lambda) ((Q lambda).restrict A) =
      Measure.map (X 0) ((Q 0).restrict A) := by
    let := hQ lambda
    let := hQ 0
    apply finiteMeasure_eq_of_bounded_product_tests
    intro φ hφ C hC
    have hg : Measurable (fun x : Fin N → E => ∏ j, φ j (x j)) := by fun_prop
    rw [integral_map (hX lambda).aemeasurable hg.aestronglyMeasurable,
      integral_map (hX 0).aemeasurable hg.aestronglyMeasurable]
    exact (brownianPredictableExponential_compensated_restrict_product hab μ times htimes
      theta htheta lambda A hA φ hφ C hC).trans
      (brownianPredictableExponential_compensated_restrict_product hab μ times htimes
        theta htheta 0 A hA φ hφ C hC).symm
  simpa [X, Q, P, brownianCompensatedIncrement] using he


/-- Cumulative observations retain the same initial event and actual first-node baseline. -/
theorem brownianPredictableExponential_compensated_restricted_nodeLaw
    {M : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (query : Fin M → Fin (N+1)) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (times 0)] A) :
    Measure.map (fun ω q => brownianValue (times (query q)) ω - brownianValue (times 0) ω -
      lambda • (∫ t in Icc a (times (query q)).val, brownianPredictableField times theta t ω))
      (((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))).restrict A) =
    Measure.map (fun ω q => brownianValue (times (query q)) ω - brownianValue (times 0) ω)
      ((μ.prod (vectorPathLaw hab ι)).restrict A) := by
  classical
  let T := fun v : Fin N → E => fun q : Fin M =>
    ∑ j : Fin N, if j.val < (query q).val then v j else 0
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro q
    apply Finset.measurable_sum
    intro j _
    by_cases hj : j.val < (query q).val <;> simp only [hj, ite_true, ite_false] <;> fun_prop
  have hX (r : ℝ) : Measurable (fun ω j => brownianCompensatedIncrement times theta r j ω) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_brownianCompensatedIncrement_at hab times htimes theta htheta r j).mono
      ((brownianHistoryFiltration hab).le _) le_rfl
  have hB : Measurable (fun (ω : Ω) (j : Fin N) => brownianIncrement (times j.castSucc) (times j.succ) ω) := by
    simpa [brownianCompensatedIncrement] using hX 0
  have h := congrArg (Measure.map T)
    (brownianPredictableExponential_compensated_restricted_vectorLaw hab μ times htimes theta htheta lambda A hA)
  rw [Measure.map_map hT (hX lambda), Measure.map_map hT hB] at h
  have hc : (T ∘ (fun ω j => brownianCompensatedIncrement times theta lambda j ω)) =
      fun ω q => brownianValue (times (query q)) ω - brownianValue (times 0) ω -
        lambda • (∫ t in Icc a (times (query q)).val, brownianPredictableField times theta t ω) := by
    funext ω q
    exact brownianCompensatedIncrement_prefix_eq_integral times htimes theta lambda (query q) ω
  have hb : (T ∘ (fun (ω : Ω) j => brownianIncrement (times j.castSucc) (times j.succ) ω)) =
      fun ω q => brownianValue (times (query q)) ω - brownianValue (times 0) ω := by
    funext ω q
    simpa [T, brownianCompensatedIncrement] using
      brownianCompensatedIncrement_prefix_eq_integral times htimes theta 0 (query q) ω
  rw [hc, hb] at h
  exact h

/-- Full initial-history restricted laws at arbitrary deterministic observation times.
The event is in the original raw F_a, and both measures remain unnormalized. -/
theorem brownianPredictableExponential_compensated_restricted_observationLaw
    {M : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (query : Fin M → Icc a b) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab ⟨a,le_rfl,hab⟩] A) :
    Measure.map (fun ω q => brownianValue (query q) ω -
      lambda • (∫ t in Icc a (query q).val, brownianPredictableField times theta t ω))
      (((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))).restrict A) =
    Measure.map (fun ω q => brownianValue (query q) ω) ((μ.prod (vectorPathLaw hab ι)).restrict A) := by
  obtain ⟨R,fine,index,hfine,hcover,hfirst,hquery⟩ := exists_brownianObservationRefinement hab times query
  have hAf : MeasurableSet[brownianHistoryFiltration hab (fine 0)] A := by
    rw [hfirst]
    exact hA
  have h := brownianPredictableExponential_compensated_restricted_nodeLaw hab μ fine hfine.monotone
    (brownianRefinedCoefficients times theta fine)
    (measurable_brownianRefinedCoefficients_at hab times theta htheta fine) lambda index A hAf
  rw [brownianPredictableExponential_refinement times htimes theta fine hfine.monotone hcover lambda,
    brownianPredictableField_refinement times htimes theta fine hfine.monotone hcover] at h
  simp only [hfirst,hquery] at h
  let P := μ.prod (vectorPathLaw hab ι)
  let density := fun ω => ENNReal.ofReal (brownianPredictableExponential times theta lambda (Fin.last N) ω)
  have hP := ae_brownianValue_initial_zero (ι := ι) hab μ
  have hQ := (withDensity_absolutelyContinuous P density).ae_eq hP
  have hl : (fun ω q => brownianValue (query q) ω -
      lambda • (∫ t in Icc a (query q).val, brownianPredictableField times theta t ω)) =ᵐ[(P.withDensity density).restrict A]
      (fun ω q => brownianValue (query q) ω - brownianValue ⟨a,le_rfl,hab⟩ ω -
        lambda • (∫ t in Icc a (query q).val, brownianPredictableField times theta t ω)) := by
    filter_upwards [ae_restrict_of_ae hQ] with ω hω
    funext q
    simp only [hω,sub_zero]
  have hr : (fun ω : Ω => fun q => brownianValue (query q) ω - brownianValue ⟨a,le_rfl,hab⟩ ω) =ᵐ[P.restrict A]
      (fun ω q => brownianValue (query q) ω) := by
    filter_upwards [ae_restrict_of_ae hP] with ω hω
    funext q
    simp only [hω,sub_zero]
  exact (Measure.map_congr hl).trans (h.trans (Measure.map_congr hr))

end SqrtDiffusion.Diffusion
