import DiffusionLower.Revision20261203.PreprocessingWrappedPhaseLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! Factorization of a genuinely tilted independent torus law, using
finite probability kernels and Tonelli with nonnegative weights. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

private theorem lintegral_prod_finite_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ} (F : Fin m → X → ℝ≥0∞)
    (hF : ∀ i, Measurable (F i)) :
    (∫⁻ x : Fin m → X, ∏ i, F i (x i) ∂Measure.pi (fun _ => μ))=
      ∏ i, ∫⁻ u, F i u ∂μ := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty,lintegral_const,measure_univ,mul_one]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) 0
    have hE : (μ.prod (Measure.pi (fun _ : Fin m => μ))).map e.symm =
        Measure.pi (fun _ : Fin (m+1) => μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0).symm.map_eq
    have hW : Measurable (fun x : Fin (m+1) → X => ∏ i, F i (x i)) :=
      Finset.measurable_prod Finset.univ (fun i _ => (hF i).comp (measurable_pi_apply i))
    rw [← hE,lintegral_map hW e.symm.measurable,Fin.prod_univ_succ]
    have he (p : X × (Fin m → X)) : e.symm p =
        Fin.cons (α:=fun _ : Fin (m+1) => X) p.1 p.2 := by
      change @Fin.insertNth m (fun _ => X) 0 p.1 p.2 = _
      exact Fin.insertNth_zero' p.1 p.2
    simp only [he,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have hRest : Measurable (fun p : Fin m → X => ∏ i, F i.succ (p i)) :=
      Finset.measurable_prod Finset.univ (fun i _ => (hF i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hF 0).aemeasurable hRest.aemeasurable,
      ih (fun i => F i.succ) (fun i => hF i.succ)]

theorem normalized_torus_wrapped_product_mean {m : ℕ} {ℓ : ℝ}
    (hℓ : 0 < ℓ) {s : ℝ≥0} (hs : s ≠ 0) (p : Fin m → ℝ) :
    (∫⁻ u : Fin m → ℝ,
      ∏ i, periodicOneDimWeight ℓ (gaussianPDF 0 s) (u i+p i) ∂
        Measure.pi (fun _ => wrappedPhaseLaw ℓ)) = 1 := by
  let _ := wrappedPhaseLaw_probability hℓ
  have hF (i : Fin m) :
      Measurable (fun u : ℝ => periodicOneDimWeight ℓ (gaussianPDF 0 s) (u+p i)) :=
    (measurable_periodicOneDimWeight ℓ (measurable_gaussianPDF _ _)).comp
      (measurable_id.add measurable_const)
  rw [lintegral_prod_finite_nonneg (wrappedPhaseLaw ℓ) _ hF]
  simp_rw [wrapped_gaussian_phase_mean hℓ hs,Finset.prod_const_one]

end
end DiffusionLower.Revision20261203
