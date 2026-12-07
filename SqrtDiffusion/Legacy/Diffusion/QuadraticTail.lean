import SqrtDiffusion.Diffusion.QuadraticExpectation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Cauchy–Schwarz for actual weighted exceptional events -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- A genuine L2 function has small weighted mass on a small measurable event. -/
theorem integral_indicator_le_sqrt_mul_measureReal {f : Ω → ℝ} (hf : MemLp f 2 P)
    (hf0 : ∀ ω, 0 ≤ f ω) {A : Set Ω} (hA : MeasurableSet A) :
    (∫ ω, A.indicator f ω ∂P) ≤
      Real.sqrt (∫ ω, (f ω)^2 ∂P)*Real.sqrt (P.real A) := by
  have hg : MemLp (A.indicator (fun _ : Ω => (1:ℝ))) 2 P :=
    MemLp.indicator hA (memLp_const 1)
  have hg0 (ω : Ω) : 0 ≤ A.indicator (fun _ : Ω => (1:ℝ)) ω := by
    by_cases h : ω ∈ A <;> simp [h]
  have hc := integral_mul_le_sqrt_of_memLp_two hf hg hf0 hg0
  have he (ω : Ω) : f ω*A.indicator (fun _ : Ω => (1:ℝ)) ω = A.indicator f ω := by
    by_cases h : ω ∈ A <;> simp [h]
  have hs (ω : Ω) : (A.indicator (fun _ : Ω => (1:ℝ)) ω)^2 =
      A.indicator (fun _ : Ω => (1:ℝ)) ω := by
    by_cases h : ω ∈ A <;> simp [h]
  have hi : (∫ ω, A.indicator (fun _ : Ω => (1:ℝ)) ω ∂P) = P.real A := by
    simpa using integral_indicator_const (μ := P) (1:ℝ) hA
  simpa only [he,hs,hi] using hc

end SqrtDiffusion.Diffusion
