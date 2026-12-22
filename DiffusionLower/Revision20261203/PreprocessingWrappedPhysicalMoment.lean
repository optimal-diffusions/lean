import DiffusionLower.Revision20261203.PreprocessingWrappedExponentialEnvelope
import Mathlib.Analysis.Convex.Integral

/-! Exact exponential tilt of the real periodic lattice measure.
Broadening the Gaussian weight remains an actual kernel, not a
softly truncated or asymptotically modeled word cloud. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3500000
variable {m n : ℕ}

theorem wrapped_gaussian_square_tilt_factor {s : ℝ} (hs : 0<s) (y : Euc m) :
    exp (‖y‖^2/(4*s))*gaussianKernel m s y=
      2^((m:ℝ)/2)*gaussianKernel m (2*s) y := by
  have hπ : 0<2*π*s := by positivity
  unfold gaussianKernel
  rw [show 2*π*(2*s)=2*(2*π*s) by ring,mul_rpow (by norm_num) hπ.le]
  rw [show -(‖y‖^2)/(2*(2*s))=‖y‖^2/(4*s)+ -(‖y‖^2)/(2*s) by
    field_simp [hs.ne']; ring,exp_add]
  have hP : (2:ℝ)^((m:ℝ)/2)*(2:ℝ)^(-(m:ℝ)/2)=1 := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),show (m:ℝ)/2+(-(m:ℝ))/2=0 by ring,rpow_zero]
  calc
    _ = ((2*π*s)^(-(m:ℝ)/2))*(exp (‖y‖^2/(4*s))*exp (-‖y‖^2/(2*s))) := by ring
    _ = _ := by
      calc
        _ = ((2:ℝ)^((m:ℝ)/2)*(2:ℝ)^(-(m:ℝ)/2))*
            ((2*π*s)^(-(m:ℝ)/2)*(exp (‖y‖^2/(4*s))*exp (-‖y‖^2/(2*s)))) := by rw [hP,one_mul]
        _ = _ := by ring

theorem wrapped_true_probability_exponential_moment_exact
    (U : Fin n → Euc m) (ell : ℝ) {s : ℝ} (hs : 0<s) :
    (∫⁻ y, ENNReal.ofReal (exp (‖y‖^2/(4*s))) ∂periodicPayload U ell s) =
      ENNReal.ofReal (2^((m:ℝ)/2)) * (empiricalWrappedKernel U ell (2*s) 0/
        empiricalWrappedKernel U ell s 0) := by
  let f := fun y : Euc m => ENNReal.ofReal (exp (‖y‖^2/(4*s)))
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ y, f y ∂periodicPayload U ell s)=_
  unfold periodicPayload rawPeriodicPayload
  rw [lintegral_smul_measure,lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac' _ hf]
  change (empiricalWrappedKernel U ell s 0)⁻¹ * (∑' j : Fin n × (Fin m → ℤ),
    (ENNReal.ofReal (ell^m/n)*ENNReal.ofReal (gaussianKernel m s (U j.1+latticeShift ell j.2)))*
      f (U j.1+latticeShift ell j.2))=_
  let J := Fin n × (Fin m → ℤ)
  let Z := empiricalWrappedKernel U ell s 0
  let B := ENNReal.ofReal (2^((m:ℝ)/2))
  let a := ENNReal.ofReal (ell^m/n)
  let y := fun j : J => U j.1+latticeShift ell j.2
  let g := fun (t : ℝ) (j : J) => ENNReal.ofReal (gaussianKernel m t (y j))
  change Z⁻¹*(∑' j:J, a*g s j*f (y j))=B*(empiricalWrappedKernel U ell (2*s) 0/Z)
  have hE (j : J) : f (y j)*g s j=B*g (2*s) j := by
    unfold f g B
    rw [←ENNReal.ofReal_mul (exp_nonneg _),
      ←ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^((m:ℝ)/2)),
      wrapped_gaussian_square_tilt_factor hs]
  calc
    _ = Z⁻¹*(∑' j:J, B*(a*g (2*s) j)) := by
      congr 1
      apply tsum_congr
      intro j
      rw [show a*g s j*f (y j)=a*(f (y j)*g s j) by ac_rfl,hE]
      ac_rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_left]
      have H : (∑' j:J, a*g (2*s) j)=empiricalWrappedKernel U ell (2*s) 0 := by
        unfold empiricalWrappedKernel
        apply tsum_congr
        intro j
        unfold a g y
        rw [sub_zero]
      rw [H,div_eq_mul_inv]
      ac_rfl

theorem wrapped_true_word_average_lower (U : Fin n → Euc m) (hn : 0<n) {ell : ℝ}
    (hl : 0<ell) {s : ℝ≥0} (hs : 0<s) (p : Euc m) :
    (wrappedScalarLower ell s)^m≤empiricalWrappedReal U ell (s:ℝ) p := by
  rw [empirical_wrapped_average_real hl hs hn]
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.2 hn
  let l := wrappedScalarLower ell s
  calc
    _ = (n:ℝ)⁻¹*∑ _i : Fin n, l^m := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,
        inv_mul_cancel₀ hn0.ne',one_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hn0.le)
      apply Finset.sum_le_sum
      intro i _
      rw [wrappedWordReal_as_product hl hs]
      have H : l^m=∏ _i : Fin m, l := by simp
      rw [H]
      exact Finset.prod_le_prod₀ (fun _ _ => (wrappedScalarLower_pos hl hs).le)
        (fun _ _ => wrappedScalarLower_le hl hs _)

end
end DiffusionLower.Revision20261203
