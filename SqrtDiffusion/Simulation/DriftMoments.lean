import SqrtDiffusion.Simulation.DriftBorelExtension
import SqrtDiffusion.Simulation.DriftPrefixReconstruction
import SqrtDiffusion.Simulation.DriftFiniteSum
import SqrtDiffusion.Simulation.AdaptedGaussianProducts

/-!
# Source-faithful real-order moments of the actual guarded estimator

Only the Borel field on `[0,h]` is assumed. The Gaussian product law is obtained
by averaging the actual common endpoint and retaining one order's increments.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Simulation

lemma driftBaseTerm_ae_eq_adaptedProduct (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν) (i : Fin r) :
    (fun s => driftBaseTerm d ν f h x F s i) =ᵐ[sharedSeedLaw d ν]
      (fun s => simplexNormalizer (ν i) h *
        adaptedGaussianProduct (ν i) (driftPrefixCoefficient d (ν i) f h x)
          (sharedBatchAdaptedCoordinates d ν h x F i s)) := by
  filter_upwards [driftBaseTerm_ae_eq_prefix d ν f hh x F i] with s hs
  rw [hs, driftPrefixProduct_eq_adapted]
  rfl


/-- Internal globally Borel form; the public theorem below derives this premise by zero extension. -/
lemma driftBaseTerm_memLp_bound_global (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β p : ℝ} (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p)
    (hf : Measurable (Function.uncurry f)) (hf_bound : ∀ t z, ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) :
    MemLp (fun s => driftBaseTerm d ν f h x F s i) (ENNReal.ofReal p) (sharedSeedLaw d ν) ∧
    eLpNorm (fun s => driftBaseTerm d ν f h x F s i) (ENNReal.ofReal p) (sharedSeedLaw d ν) ≤
      ENNReal.ofReal (simplexNormalizer (ν i) h *
        (β * Real.sqrt (p - 1) / Real.sqrt 2) ^ (ν i)) := by
  let : IsProbabilityMeasure (simplexMeasure (ν i) h) := isProbabilityMeasure_simplexMeasure (ν i) hh
  let G := adaptedGaussianProduct (ν i) (driftPrefixCoefficient d (ν i) f h x)
  let A := sharedBatchAdaptedCoordinates d ν h x F i
  have hA := sharedBatchAdaptedCoordinates_preserving d ν hh x F i
  have hm := adaptedGaussianProduct_memLp_bound
    (μ := (simplexMeasure (ν i) h).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (ν i) p β hp hβ (driftPrefixCoefficient d (ν i) f h x)
    (measurable_driftPrefixCoefficient d (ν i) f hf h x)
    (norm_driftPrefixCoefficient_le d (ν i) f hf_bound h x)
  have he := driftBaseTerm_ae_eq_adaptedProduct d ν f hh x F i
  have hmS : MemLp (G ∘ A) (ENNReal.ofReal p) (sharedSeedLaw d ν) :=
    hm.1.comp_measurePreserving hA
  refine ⟨(hmS.const_mul (simplexNormalizer (ν i) h)).ae_eq he.symm, ?_⟩
  calc
    _ = eLpNorm (simplexNormalizer (ν i) h • (G ∘ A)) (ENNReal.ofReal p)
        (sharedSeedLaw d ν) := eLpNorm_congr_ae he
    _ = ENNReal.ofReal (simplexNormalizer (ν i) h) *
        eLpNorm (G ∘ A) (ENNReal.ofReal p) (sharedSeedLaw d ν) := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (simplexNormalizer_pos (ν i) hh).le]
    _ = ENNReal.ofReal (simplexNormalizer (ν i) h) *
        eLpNorm G (ENNReal.ofReal p)
          (((simplexMeasure (ν i) h).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).prod
            (bridgeVectorLaw d (ν i))) := by
      rw [eLpNorm_comp_measurePreserving hm.1.aestronglyMeasurable hA]
      rfl
    _ ≤ ENNReal.ofReal (simplexNormalizer (ν i) h) *
        ENNReal.ofReal ((β * Real.sqrt (p - 1) / Real.sqrt 2) ^ (ν i)) := by
      exact mul_le_mul_right hm.2 _
    _ = _ := (ENNReal.ofReal_mul (simplexNormalizer_pos (ν i) hh).le).symm

/-- Exact real-order bound for the actual guarded, finite-family term. -/
theorem driftBaseTerm_memLp_bound (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β p : ℝ} (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0 : ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) :
    MemLp (fun s => driftBaseTerm d ν f h x F s i) (ENNReal.ofReal p) (sharedSeedLaw d ν) ∧
    eLpNorm (fun s => driftBaseTerm d ν f h x F s i) (ENNReal.ofReal p) (sharedSeedLaw d ν) ≤
      ENNReal.ofReal (simplexNormalizer (ν i) h *
        (β * Real.sqrt (p - 1) / Real.sqrt 2) ^ (ν i)) := by
  simpa only [driftBaseTerm_zeroExtension] using
    driftBaseTerm_memLp_bound_global d ν (driftZeroExtension d f h) hh hβ hp
      (measurable_driftZeroExtension d f h hf) (driftZeroExtension_bound f hβ hf_bound) x F i

lemma integral_driftBaseTerm_eq_zero_global (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (Function.uncurry f)) (hf_bound : ∀ t z, ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) (hi : 0 < ν i) :
    Integrable (fun s => driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) ∧
    (∫ s, driftBaseTerm d ν f h x F s i ∂sharedSeedLaw d ν) = 0 := by
  let : IsProbabilityMeasure (simplexMeasure (ν i) h) := isProbabilityMeasure_simplexMeasure (ν i) hh
  have hm := driftBaseTerm_memLp_bound_global d ν f hh hβ (p := 2) (by norm_num)
    hf hf_bound x F i
  have hiS := hm.1.integrable (by norm_num)
  have hA := sharedBatchAdaptedCoordinates_preserving d ν hh x F i
  have hz := adaptedGaussianProduct_integral_eq_zero
    (μ := (simplexMeasure (ν i) h).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (ν i) β hβ (driftPrefixCoefficient d (ν i) f h x)
    (measurable_driftPrefixCoefficient d (ν i) f hf h x)
    (norm_driftPrefixCoefficient_le d (ν i) f hf_bound h x) hi
  refine ⟨hiS, ?_⟩
  rw [integral_congr_ae (driftBaseTerm_ae_eq_adaptedProduct d ν f hh x F i), integral_const_mul]
  have hmap := integral_map hA.aemeasurable (hA.map_eq.symm ▸ hz.1.aestronglyMeasurable)
  rw [hA.map_eq] at hmap
  rw [← hmap]
  exact congrArg (fun v => simplexNormalizer (ν i) h * v) hz.2 |>.trans (mul_zero _)

/-- Positive-order actual terms are integrable and have mean zero. -/
theorem integral_driftBaseTerm_eq_zero (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0 : ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r) (hi : 0 < ν i) :
    Integrable (fun s => driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) ∧
    (∫ s, driftBaseTerm d ν f h x F s i ∂sharedSeedLaw d ν) = 0 := by
  simpa only [driftBaseTerm_zeroExtension] using
    integral_driftBaseTerm_eq_zero_global d ν (driftZeroExtension d f h) hh hβ
      (measurable_driftZeroExtension d f h hf) (driftZeroExtension_bound f hβ hf_bound) x F i hi

/-- The mean-one conclusion is about the actual guarded manuscript statistic. -/
theorem integral_driftBaseEstimator_manuscript_eq_one (d m : ℕ) (f : DriftFunction d)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0 : ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d (manuscriptOrders m)) :
    Integrable (fun s => (driftBaseEstimator d (manuscriptOrders m) f h x F s).2.2.1)
      (sharedSeedLaw d (manuscriptOrders m)) ∧
    (∫ s, (driftBaseEstimator d (manuscriptOrders m) f h x F s).2.2.1
      ∂sharedSeedLaw d (manuscriptOrders m)) = 1 := by
  have hz (i : Fin m) := integral_driftBaseTerm_eq_zero d (manuscriptOrders m) f hh hβ hf hf_bound
    x F i (Nat.succ_pos i.val)
  exact driftBaseEstimator_integral_of_terms d (manuscriptOrders m) f hh x F
    (fun i => (hz i).1) (fun i => (hz i).2)

/-- Required finite-sum moment bound for the actual centered statistic, without cross-order independence. -/
theorem driftBaseEstimator_manuscript_centered_memLp_bound (d m : ℕ) (f : DriftFunction d)
    {h β p : ℝ} (hh : 0 < h) (hβ : 0 ≤ β) (hp : 2 ≤ p)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) => f q.1.val q.2))
    (hf_bound : ∀ t ∈ Icc (0 : ℝ) h, ∀ z : EuclideanSpace ℝ (Fin d), ‖f t z‖ ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d (manuscriptOrders m)) :
    let U := fun s => (driftBaseEstimator d (manuscriptOrders m) f h x F s).2.2.1
    MemLp (fun s => U s - 1) (ENNReal.ofReal p) (sharedSeedLaw d (manuscriptOrders m)) ∧
    eLpNorm (fun s => U s - 1) (ENNReal.ofReal p) (sharedSeedLaw d (manuscriptOrders m)) ≤
      ∑ i : Fin m, ENNReal.ofReal (simplexNormalizer (i.val + 1) h *
        (β * Real.sqrt (p - 1) / Real.sqrt 2) ^ (i.val + 1)) := by
  have hm (i : Fin m) := driftBaseTerm_memLp_bound d (manuscriptOrders m) f hh hβ hp hf hf_bound x F i
  exact driftBaseEstimator_memLp_sub_one_of_terms d (manuscriptOrders m) f hh x F
    (ENNReal.one_le_ofReal.mpr (by linarith)) _ (fun i => (hm i).1) (fun i => (hm i).2)

end SqrtDiffusion.Simulation
