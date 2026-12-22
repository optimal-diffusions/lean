import DiffusionLower.Revision20261203.PreprocessingWrappedBlindRecognition

/-! The calibrated blind receiver. With a sufficiently large fixed
period, the true retained periodic event is exponentially unlikely. -/

open MeasureTheory ProbabilityTheory Real Set Metric
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1900000
variable {m n : ℕ}

theorem actual_wrapped_blind_probability_on_paper_scale
    {beta ell : ℝ} (hl : 0<ell) (hL : 2*beta+4+log (2*π)/2≤log ell)
    (hn : (n:ℝ)≤exp (2*beta*m)) (x : Euc m)
    (E : Set (Fin n → Fin m → ℝ)) (hE : MeasurableSet E)
    (hMass : (1/2:ℝ≥0∞)≤(iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) n) E) :
    (retainedBookLaw (iidLaw (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) n) E)
      {U | x∈periodicPayloadRecognition (wrappedPhaseCloud U) ell (2*sqrt m)} ≤
      2*ENNReal.ofReal (exp (-2*m)) := by
  have W := wrapped_blind_recognition_retained_bound hl (show 0≤2*sqrt (m:ℝ) by positivity)
    (s:=1) (by norm_num) x E hE hMass
  let C := ell^m*((2*π)^(-(m:ℝ)/2)*exp (-(2*sqrt m)^2/2))
  dsimp only at W
  simp only [NNReal.coe_one,mul_one] at W
  have hC : 0<C := by unfold C; positivity
  have hCe : exp ((2*beta+2)*m)≤C := by
    unfold C
    rw [show ell^m=exp ((m:ℝ)*log ell) by
      rw [exp_nat_mul,exp_log hl]]
    rw [rpow_def_of_pos (show 0<2*π by positivity),←exp_add,←exp_add]
    apply exp_le_exp.2
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg m)]
    have H := mul_le_mul_of_nonneg_right hL (show 0≤(m:ℝ) by positivity)
    nlinarith only [H]
  refine W.trans ?_
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_inv_of_pos hC, mul_assoc,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  apply mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  calc
    (n:ℝ)*C⁻¹ ≤ exp (2*beta*m)*(exp ((2*beta+2)*m))⁻¹ :=
      mul_le_mul hn ((inv_le_inv₀ hC (exp_pos _)).2 hCe) (inv_nonneg.2 hC.le) (exp_nonneg _)
    _ = exp (-2*m) := by rw [←exp_neg,←exp_add]; congr 1; ring

end
end DiffusionLower.Revision20261203
