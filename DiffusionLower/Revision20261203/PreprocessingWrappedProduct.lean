import DiffusionLower.Revision20261203.PreprocessingWrappedConvolution
import DiffusionLower.Revision20261203.PreprocessingWrappedPhaseLaw
import Mathlib.MeasureTheory.Integral.Pi

/-! The exact product structure used by the wrapped-cloud entropy
cutoff; this includes the measure-theoretic independence on each torus
coordinate and not just a formal Gaussian exponent identity. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

theorem ENNReal_tsum_finite_lattice_product {m : ℕ}
    (f : Fin m → ℤ → ℝ≥0∞) :
    (∑' q : Fin m → ℤ, ∏ i, f i (q i))=∏ i, ∑' j : ℤ, f i j := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.prod_empty]
    rw [tsum_eq_single (fun i : Fin 0 => Fin.elim0 i)]
    intro b hb
    exact (hb (Subsingleton.elim _ _)).elim
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℤ) 0
    have hEq : (∑' p : ℤ × (Fin m → ℤ), ∏ i, f i (e.symm p i)) =
        ∑' q : Fin (m+1) → ℤ, ∏ i, f i (q i) :=
      e.toEquiv.symm.tsum_eq (fun q : Fin (m+1) → ℤ => ∏ i, f i (q i))
    rw [← hEq,ENNReal.tsum_prod',Fin.prod_univ_succ]
    have he (a : ℤ) (b : Fin m → ℤ) : e.symm (a,b) =
        Fin.cons (α:=fun _ : Fin (m+1) => ℤ) a b := by
      change @Fin.insertNth m (fun _ => ℤ) 0 a b = _
      exact Fin.insertNth_zero' a b
    simp only [he,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left,ih (fun i => f i.succ)]
    rw [ENNReal.tsum_mul_right]

theorem euc_gaussian_is_product {m : ℕ} {s : ℝ≥0} (hs : 0 < s) (u : Euc m) :
    ENNReal.ofReal (gaussianKernel m (s:ℝ) u) = ∏ i, gaussianPDF 0 s (u i) := by
  have hPos : 0 < 2*Real.pi*(s:ℝ) := by positivity
  have hPow : (2*Real.pi*(s:ℝ))^(-(m:ℝ)/2) =
      ((Real.sqrt (2*Real.pi*(s:ℝ)))⁻¹)^m := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hPos.le,← Real.rpow_mul_natCast hPos.le]
    congr 1
    ring
  have hNorm : ‖u‖^2 = ∑ i, (u i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  have hG (i : Fin m) : 0 ≤ gaussianPDFReal 0 s (u i) := by
    unfold gaussianPDFReal
    positivity
  simp only [gaussianPDF,← ENNReal.ofReal_prod_of_nonneg (fun i _ => hG i)]
  congr 1
  unfold gaussianKernel gaussianPDFReal
  simp only [sub_zero]
  rw [hPow,hNorm,Finset.prod_mul_distrib,← Real.exp_sum,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  congr 2
  rw [← Finset.sum_neg_distrib,← Finset.sum_div]

theorem raw_wrapped_word_is_torus_product {m : ℕ} {s : ℝ≥0}
    (hs : 0 < s) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u p : Euc m) :
    (∑' h : Fin m → ℤ, ENNReal.ofReal (ℓ^m)*
      ENNReal.ofReal (gaussianKernel m (s:ℝ) (u+latticeShift ℓ h-p))) =
      ∏ i, periodicOneDimWeight ℓ (gaussianPDF 0 s) (u i-p i) := by
  have hCoord (h : Fin m → ℤ) (i : Fin m) :
      (u+latticeShift ℓ h-p) i = (u i-p i) + ℓ*h i := by
    change u i+ℓ*h i-p i=_
    ring
  unfold periodicOneDimWeight
  rw [ENNReal.tsum_mul_left,ENNReal.ofReal_pow hℓ,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  simp_rw [euc_gaussian_is_product hs,hCoord]
  exact ENNReal_tsum_finite_lattice_product
    (fun (i : Fin m) (j : ℤ) => gaussianPDF 0 s (u i-p i+ℓ*j))

end
end DiffusionLower.Revision20261203
