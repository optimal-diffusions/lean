import SqrtDiffusion.Diffusion.BrownianCompensatedArrayCell
import SqrtDiffusion.Diffusion.BrownianFiniteRefinement

/-! # Exact density preservation under actual finite-grid refinement

The refined coefficients are the literal old half-open field evaluated at the
fine left nodes. Added nodes outside the old support therefore retain zero
coefficients. Both grids use the same interval and labelled path carrier.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] {a b : ℝ} {N M : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- The literal finite energy is unchanged pathwise by a monotone covering refinement. -/
theorem brownianPredictableEnergy_refinement
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) :
    brownianPredictableEnergy fine (brownianRefinedCoefficients times theta fine) (Fin.last M) =
      brownianPredictableEnergy times theta (Fin.last N) := by
  funext ω
  rw [brownianPredictableEnergy_eq_integral_field_sq fine hfine,
    brownianPredictableEnergy_eq_integral_field_sq times htimes,
    brownianPredictableField_refinement times htimes theta fine hfine hcover]

/-- The entire terminal exponential, not only its mass, is identical on every path. -/
theorem brownianPredictableExponential_refinement
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ) :
    brownianPredictableExponential fine (brownianRefinedCoefficients times theta fine)
      lambda (Fin.last M) = brownianPredictableExponential times theta lambda (Fin.last N) := by
  funext ω
  unfold brownianPredictableExponential
  rw [congrFun (brownianPredictableSum_refinement times htimes theta fine hfine hcover) ω,
    congrFun (brownianPredictableEnergy_refinement times htimes theta fine hfine hcover) ω]

/-- A fine-cell test is weighted by the original terminal density. This is one
actual fine cell; aggregation across several cells remains a separate theorem. -/
theorem brownianPredictableExponential_compensated_refined_cell [MeasurableSpace H]
    (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (times : Fin (N+1) → Icc a b) (htimes : Monotone times) (theta : Fin N → Ω → E)
    (htheta : ∀ j, Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
    (fine : Fin (M+1) → Icc a b) (hfine : Monotone fine)
    (hcover : Set.range times ⊆ Set.range fine) (lambda : ℝ) (j : Fin M)
    (f : Ω → ℝ) (hf : Measurable[brownianHistoryFiltration hab (fine j.castSucc)] f)
    (F : ℝ) (hF : ∀ ω, ‖f ω‖≤F) (φ : E → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ x, ‖φ x‖≤C) :
    Integrable (fun ω => f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      φ (brownianIncrement (fine j.castSucc) (fine j.succ) ω -
        (lambda*((fine j.succ).val-(fine j.castSucc).val)) •
          brownianRefinedCoefficients times theta fine j ω))
      (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω *
      φ (brownianIncrement (fine j.castSucc) (fine j.succ) ω -
        (lambda*((fine j.succ).val-(fine j.castSucc).val)) •
          brownianRefinedCoefficients times theta fine j ω)
      ∂μ.prod (vectorPathLaw hab ι)) =
      (∫ ω, f ω * brownianPredictableExponential times theta lambda (Fin.last N) ω
        ∂μ.prod (vectorPathLaw hab ι)) *
      (∫ g, φ (Real.sqrt ((fine j.succ).val-(fine j.castSucc).val) • g) ∂stdGaussian E) := by
  have hmeas := measurable_brownianRefinedCoefficients_at hab times theta htheta fine
  have h := brownianPredictableExponential_compensated_cell hab μ fine hfine
    (brownianRefinedCoefficients times theta fine) hmeas lambda j (Fin.last M)
    (Fin.le_last _) f hf F hF φ hφ C hC
  rw [brownianPredictableExponential_refinement times htimes theta fine hfine hcover lambda] at h
  exact h

end SqrtDiffusion.Diffusion
