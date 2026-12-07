import SqrtDiffusion.Diffusion.BrownianCompensatedProductTests
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian

/-- Bounded Borel product tests determine a finite-dimensional probability law.
The rectangle proof includes degenerate coordinate laws. -/
theorem map_eq_pi_of_bounded_product_tests
    {Ω E I : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype I]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (ν : I → Measure E)
    [∀ i, IsProbabilityMeasure (ν i)] (X : Ω → I → E) (hX : Measurable X)
    (hprod : ∀ (φ : I → E → ℝ), (∀ i, Measurable (φ i)) →
      ∀ (C : I → ℝ), (∀ i x, ‖φ i x‖ ≤ C i) →
      (∫ ω, ∏ i, φ i (X ω i) ∂Q) = ∏ i, ∫ x, φ i x ∂ν i) :
    Measure.map X Q = Measure.pi ν := by
  classical
  have : IsProbabilityMeasure (Measure.map X Q) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  symm
  apply Measure.pi_eq
  intro s hs
  have hm := MeasurableSet.univ_pi hs
  have hφ (i : I) : Measurable ((s i).indicator (fun _ : E => (1 : ℝ))) :=
    measurable_const.indicator (hs i)
  have hb (i : I) (x : E) : ‖(s i).indicator (fun _ : E => (1 : ℝ)) x‖ ≤ 1 := by
    by_cases h : x ∈ s i <;> simp [h]
  have hid (x : I → E) :
      (∏ i, (s i).indicator (fun _ : E => (1 : ℝ)) (x i)) =
        (univ.pi s).indicator (fun _ => (1 : ℝ)) x := by
    simp only [Set.indicator, Finset.prod_boole, Finset.mem_univ, forall_true_left,
      mem_univ_pi]
  have h := hprod (fun i => (s i).indicator (fun _ => (1 : ℝ))) hφ (fun _ => 1) hb
  simp_rw [hid] at h
  simp only [integral_indicator_const (1 : ℝ) (hs _), smul_eq_mul, mul_one] at h
  have hi := integral_map hX.aemeasurable
    (((measurable_const : Measurable (fun _ : I → E => (1 : ℝ))).indicator hm).aestronglyMeasurable (μ := Measure.map X Q))
  rw [integral_indicator_const (1 : ℝ) hm] at hi
  simp only [smul_eq_mul, mul_one] at hi
  have hr : (Measure.map X Q).real (univ.pi s) = ∏ i, (ν i).real (s i) := hi.trans h
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (ENNReal.prod_lt_top (fun i _ => measure_lt_top (ν i) (s i))).ne).mp
  simpa only [Measure.real, ENNReal.toReal_prod] using hr

variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- The entire actual finite compensated-increment vector has its independent
Gaussian product law under the literal original terminal density. -/
theorem brownianPredictableExponential_compensated_vectorLaw [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) :
    Measure.map (fun ω j => brownianCompensatedIncrement times theta lambda j ω)
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))) =
      Measure.pi (fun j : Fin N => Measure.map
        (fun g : E => Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
        (stdGaussian E)) := by
  classical
  let P := μ.prod (vectorPathLaw hab ι)
  let Z := brownianPredictableExponential times theta lambda (Fin.last N)
  let Q := P.withDensity (fun ω => ENNReal.ofReal (Z ω))
  let ν := fun j : Fin N => Measure.map
    (fun g : E => Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g) (stdGaussian E)
  have hZ : Measurable Z :=
    (measurable_brownianPredictableExponential_at hab times htimes theta htheta lambda
      (Fin.last N)).mono ((brownianHistoryFiltration hab).le _) le_rfl
  have hZn : ∀ ω, 0 ≤ Z ω := by intro ω; unfold Z brownianPredictableExponential; positivity
  have hmass := brownianPredictableExponential_mass hab μ times htimes theta htheta lambda (Fin.last N)
  have hQ : IsProbabilityMeasure Q := by
    constructor
    change P.withDensity (fun ω => ENNReal.ofReal (Z ω)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hmass.1 (Filter.Eventually.of_forall hZn)]
    simp only [hmass.2, ENNReal.ofReal_one]
  have hX : Measurable (fun ω j => brownianCompensatedIncrement times theta lambda j ω) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_brownianCompensatedIncrement_at hab times htimes theta htheta lambda j).mono
      ((brownianHistoryFiltration hab).le _) le_rfl
  change Measure.map _ Q = Measure.pi ν
  apply map_eq_pi_of_bounded_product_tests Q ν _ hX
  intro φ hφ C hC
  have hp (q : Fin N → ℝ) : Fin.partialProd q (Fin.last N) = ∏ j, q j := by
    change (List.take N (List.ofFn q)).prod = _
    rw [show List.take N (List.ofFn q) = List.ofFn q by simp]
    exact List.prod_ofFn
  have h := (brownianPredictableExponential_compensated_product hab μ times htimes theta htheta
    lambda (fun _ => 1) measurable_const 1 (fun _ => by norm_num) φ hφ C hC (Fin.last N)).2
  simp only [one_mul, hmass.2, brownianCompensatedTestPrefix, hp] at h
  have hd := integral_withDensity_eq_integral_toReal_smul (μ := P)
    hZ.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun ω => ∏ j, φ j (brownianCompensatedIncrement times theta lambda j ω))
  simp only [ENNReal.toReal_ofReal (hZn _), smul_eq_mul] at hd
  rw [hd]
  change (∫ ω, Z ω * ∏ j, φ j (brownianCompensatedIncrement times theta lambda j ω) ∂P) = _
  rw [h]
  apply Finset.prod_congr rfl
  intro j _
  exact (integral_map (by fun_prop) (hφ j).aestronglyMeasurable).symm

/-- Covering refinements preserve the original density in the vector-law identity. -/
theorem brownianPredictableExponential_compensated_refined_vectorLaw [MeasurableSpace H]
    {M : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ) :
    Measure.map (fun ω j => brownianCompensatedIncrement fine
      (brownianRefinedCoefficients times theta fine) lambda j ω)
      ((μ.prod (vectorPathLaw hab ι)).withDensity (fun ω => ENNReal.ofReal
        (brownianPredictableExponential times theta lambda (Fin.last N) ω))) =
      Measure.pi (fun j : Fin M => Measure.map
        (fun g : E => Real.sqrt ((fine j.succ).val-(fine j.castSucc).val) • g)
        (stdGaussian E)) := by
  have h := brownianPredictableExponential_compensated_vectorLaw hab μ fine hfine
    (brownianRefinedCoefficients times theta fine)
    (measurable_brownianRefinedCoefficients_at hab times theta htheta fine) lambda
  rw [brownianPredictableExponential_refinement times htimes theta fine hfine hcover lambda] at h
  exact h

/-- Initial raw-history events retain their exact weighted rectangle tests.
Together with vector-law uniqueness this records the full-label factorization,
without imposing a deterministic starting label. -/
theorem brownianPredictableExponential_compensated_initial_event [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (A : Set Ω)
    (hA : MeasurableSet[brownianHistoryFiltration hab (times 0)] A)
    (s : Fin N → Set E) (hs : ∀ j, MeasurableSet (s j)) :
    Integrable (fun ω => A.indicator (fun _ => (1 : ℝ)) ω *
      brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestPrefix times theta lambda
        (fun j => (s j).indicator (fun _ => (1 : ℝ))) (Fin.last N) ω)
      (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω *
      brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestPrefix times theta lambda
        (fun j => (s j).indicator (fun _ => (1 : ℝ))) (Fin.last N) ω
      ∂μ.prod (vectorPathLaw hab ι)) =
    (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω *
      brownianPredictableExponential times theta lambda (Fin.last N) ω
      ∂μ.prod (vectorPathLaw hab ι)) *
    Fin.partialProd (fun j => ∫ g,
      (s j).indicator (fun _ => (1 : ℝ))
        (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
      ∂stdGaussian E) (Fin.last N) := by
  classical
  apply brownianPredictableExponential_compensated_product hab μ times htimes theta htheta lambda
    _ (measurable_const.indicator hA) 1 _ _ (fun j => measurable_const.indicator (hs j)) (fun _ => 1)
  · intro j x
    by_cases h : x ∈ s j <;> simp [h]
  · intro ω
    by_cases h : ω ∈ A <;> simp [h]

end SqrtDiffusion.Diffusion
