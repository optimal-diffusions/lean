import SqrtDiffusion.Diffusion.BrownianExponentialRefinement
import Mathlib.Algebra.BigOperators.Fin

/-! # Bounded product tests of actual compensated grid increments

All products use the original full labelled probability law and the literal
terminal finite exponential. This identifies product tests on the actual grid;
aggregation across multiple cells is not asserted here.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

def brownianCompensatedIncrement (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → E) (lambda : ℝ) (j : Fin N) (ω : Ω) : E :=
  brownianIncrement (times j.castSucc) (times j.succ) ω -
    (lambda*((times j.succ).val-(times j.castSucc).val)) • theta j ω

def brownianCompensatedTestPrefix (times : Fin (N+1) → Icc a b)
    (theta : Fin N → Ω → E) (lambda : ℝ) (φ : Fin N → E → ℝ)
    (k : Fin (N+1)) (ω : Ω) : ℝ :=
  Fin.partialProd (fun j => φ j (brownianCompensatedIncrement times theta lambda j ω)) k

/-- Compensated cell values remain measurable in the original full right-node history. -/
theorem measurable_brownianCompensatedIncrement_at [MeasurableSpace H]
    (hab : a≤b) (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (j : Fin N) :
    Measurable[brownianHistoryFiltration hab (times j.succ)]
      (brownianCompensatedIncrement times theta lambda j) := by
  let : MeasurableSpace Ω := brownianHistoryFiltration hab (times j.succ)
  have hst := htimes (show j.castSucc≤j.succ from Nat.le_succ _)
  have ht := (htheta j).mono ((brownianHistoryFiltration hab).mono hst) le_rfl
  have hleft := measurable_brownianValue_at (H := H) (ι := ι) hab hst
  have hright := measurable_brownianValue_at (H := H) (ι := ι) hab
    (show times j.succ≤times j.succ from le_rfl)
  unfold brownianCompensatedIncrement brownianIncrement
  fun_prop

/-- Prefix products have genuine raw measurability and a deterministic finite bound. -/
theorem brownianCompensatedTestPrefix_measurable_bound [MeasurableSpace H]
    (hab : a≤b) (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
    (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (φ : Fin N → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) (k : Fin (N+1)) :
    Measurable[brownianHistoryFiltration hab (times k)]
      (brownianCompensatedTestPrefix times theta lambda φ k) ∧
    (∀ ω, ‖brownianCompensatedTestPrefix times theta lambda φ k ω‖ ≤ Fin.partialProd C k) := by
  refine Fin.induction ?_ (fun j ih => ?_) k
  · simp only [brownianCompensatedTestPrefix, Fin.partialProd_zero]
    exact ⟨measurable_const, fun _ => by norm_num⟩
  · have he : brownianCompensatedTestPrefix times theta lambda φ j.succ =
        fun ω => brownianCompensatedTestPrefix times theta lambda φ j.castSucc ω *
          φ j (brownianCompensatedIncrement times theta lambda j ω) := by
      funext ω
      exact Fin.partialProd_succ _ j
    rw [he, Fin.partialProd_succ]
    have hm := ih.1.mono ((brownianHistoryFiltration hab).mono
      (htimes (show j.castSucc≤j.succ from Nat.le_succ _))) le_rfl
    refine ⟨hm.mul ((hφ j).comp
      (measurable_brownianCompensatedIncrement_at hab times htimes theta htheta lambda j)), ?_⟩
    intro ω
    rw [norm_mul]
    exact mul_le_mul (ih.2 ω) (hC j _) (norm_nonneg _)
      ((norm_nonneg _).trans (ih.2 ω))

/-- Joint product-test factorization under the actual terminal density. The
full original initial history is retained in the bounded multiplier f. -/
theorem brownianPredictableExponential_compensated_product [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (lambda : ℝ) (f : Ω → ℝ)
    (hf : Measurable[brownianHistoryFiltration hab (times 0)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F)
    (φ : Fin N → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin N → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) (k : Fin (N+1)) :
    Integrable (fun ω => f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestPrefix times theta lambda φ k ω) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestPrefix times theta lambda φ k ω ∂μ.prod (vectorPathLaw hab ι)) =
      (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω
        ∂μ.prod (vectorPathLaw hab ι)) *
      Fin.partialProd (fun j => ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
        ∂stdGaussian E) k := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Z := brownianPredictableExponential times theta lambda (Fin.last N)
  let T := brownianCompensatedTestPrefix times theta lambda φ
  let q := fun j : Fin N => ∫ g, φ j (Real.sqrt ((times j.succ).val-(times j.castSucc).val) • g)
    ∂stdGaussian E
  have htest := brownianCompensatedTestPrefix_measurable_bound hab times htimes theta htheta lambda φ hφ C hC
  have hbase := brownianPredictableExponential_weighted_prefix hab μ times htimes theta htheta
    lambda 0 (Fin.last N) (Fin.zero_le _) f hf F hF
  change Integrable (fun ω => f ω * Z ω * T k ω) P ∧
    (∫ ω, f ω * Z ω * T k ω ∂P) = (∫ ω, f ω * Z ω ∂P) * Fin.partialProd q k
  refine Fin.induction ?_ (fun j ih => ?_) k
  · simpa only [T, brownianCompensatedTestPrefix, Fin.partialProd_zero, mul_one] using
      (And.intro hbase.1 (rfl : (∫ ω, f ω * Z ω ∂P) = _))
  · have hfm := hf.mono ((brownianHistoryFiltration hab).mono (htimes (Fin.zero_le j.castSucc))) le_rfl
    have hfmul := hfm.mul (htest j.castSucc).1
    have hfb : ∀ ω, ‖f ω * T j.castSucc ω‖ ≤ F * Fin.partialProd C j.castSucc := by
      intro ω
      rw [norm_mul]
      exact mul_le_mul (hF ω) ((htest j.castSucc).2 ω) (norm_nonneg _)
        ((norm_nonneg _).trans (hF ω))
    have hs := brownianPredictableExponential_compensated_cell hab μ times htimes theta htheta
      lambda j (Fin.last N) (Fin.le_last _) (fun ω => f ω * T j.castSucc ω)
      hfmul (F * Fin.partialProd C j.castSucc) hfb (φ j) (hφ j) (C j) (hC j)
    have he : (fun ω => (f ω * T j.castSucc ω) * Z ω *
        φ j (brownianCompensatedIncrement times theta lambda j ω)) =
        (fun ω => f ω * Z ω * T j.succ ω) := by
      funext ω
      dsimp only [T, brownianCompensatedTestPrefix]
      rw [Fin.partialProd_succ]
      ring
    have hp : (fun ω => (f ω * T j.castSucc ω) * Z ω) =
        (fun ω => f ω * Z ω * T j.castSucc ω) := by funext ω; ring
    change Integrable (fun ω => (f ω * T j.castSucc ω) * Z ω *
      φ j (brownianCompensatedIncrement times theta lambda j ω)) P ∧
      (∫ ω, (f ω * T j.castSucc ω) * Z ω *
        φ j (brownianCompensatedIncrement times theta lambda j ω) ∂P) =
        (∫ ω, (f ω * T j.castSucc ω) * Z ω ∂P) * q j at hs
    rw [he, hp] at hs
    refine ⟨hs.1, ?_⟩
    rw [hs.2, ih.2, Fin.partialProd_succ, mul_assoc]

/-- Refined-grid product tests retain the original terminal finite density. -/
theorem brownianPredictableExponential_compensated_refined_product [MeasurableSpace H]
    {M : ℕ} (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ)
    (f : Ω → ℝ) (hf : Measurable[brownianHistoryFiltration hab (fine 0)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F)
    (φ : Fin M → E → ℝ) (hφ : ∀ j, Measurable (φ j))
    (C : Fin M → ℝ) (hC : ∀ j x, ‖φ j x‖≤C j) (k : Fin (M+1)) :
    Integrable (fun ω => f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestPrefix fine (brownianRefinedCoefficients times theta fine)
        lambda φ k ω) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      brownianCompensatedTestPrefix fine (brownianRefinedCoefficients times theta fine)
        lambda φ k ω ∂μ.prod (vectorPathLaw hab ι)) =
      (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω
        ∂μ.prod (vectorPathLaw hab ι)) *
      Fin.partialProd (fun j => ∫ g, φ j (Real.sqrt ((fine j.succ).val-(fine j.castSucc).val) • g)
        ∂stdGaussian E) k := by
  have h := brownianPredictableExponential_compensated_product hab μ fine hfine
    (brownianRefinedCoefficients times theta fine)
    (measurable_brownianRefinedCoefficients_at hab times theta htheta fine)
    lambda f hf F hF φ hφ C hC k
  rw [brownianPredictableExponential_refinement times htimes theta fine hfine hcover lambda] at h
  exact h

end SqrtDiffusion.Diffusion
