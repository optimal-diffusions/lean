import DiffusionLower.Revision20261203.PreprocessingWrappedInformationGradient
import DiffusionLower.Revision20261203.PreprocessingImportanceValue

/-! Actual wrapped likelihood mass and first spatial derivative, for
a fixed sample size outside the information window of (A.20). -/

open MeasureTheory ProbabilityTheory Real Set InnerProductSpace
open DiffusionLower.SquareRoot.ImportanceCutoff
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
variable {m n : ℕ}

def wrappedUnitGradient (ell : ℝ) (s : ℝ≥0) (p : Euc m) (u : Fin m → ℝ) : Euc m :=
  (1+wrappedLogGradientUpper m ell s)⁻¹ • wrappedLogGradient ell s p u

theorem wrappedLogGradientUpper_nonneg {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s) :
    0 ≤ wrappedLogGradientUpper m ell s :=
  mul_nonneg (sqrt_nonneg _)
    (div_nonneg (wrappedDerivativeUpper_nonneg hL s) (wrappedScalarLower_pos hL hs).le)

theorem wrappedUnitGradient_norm_le {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) (u : Fin m → ℝ) : ‖wrappedUnitGradient ell s p u‖ ≤ 1 := by
  let C := wrappedLogGradientUpper m ell s
  have hC : 0 ≤ C := wrappedLogGradientUpper_nonneg hL hs
  have hP : 0 < 1+C := by linarith
  unfold wrappedUnitGradient
  change ‖(1+C)⁻¹ • wrappedLogGradient ell s p u‖ ≤ 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hP),← div_eq_inv_mul]
  apply (div_le_one hP).2
  exact (wrappedLogGradient_norm_le hL hs p u).trans (by linarith)

theorem wrappedUnitGradient_tilted_mean_zero {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s)
    (p : Euc m) :
    (∫ u, wrappedUnitGradient ell s p u ∂weightedLaw
      (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) (wrappedWordReal ell s p)) = 0 := by
  unfold wrappedUnitGradient
  rw [integral_smul,wrappedLogGradient_tilted_mean_zero hL hs,smul_zero]

theorem wrappedUnitGradient_measurable (ell : ℝ) (s : ℝ≥0) (p : Euc m) :
    Measurable (wrappedUnitGradient ell s p) := by
  change Measurable (fun u => (1+wrappedLogGradientUpper m ell s)⁻¹ • wrappedLogGradient ell s p u)
  exact (wrappedLogGradient_measurable ell s p).const_smul ((1+wrappedLogGradientUpper m ell s)⁻¹ : ℝ)

theorem wrapped_word_integrable {ell : ℝ} (hL : 0 < ell) {s : ℝ≥0} (hs : 0 < s) (p : Euc m) :
    Integrable (wrappedWordReal ell s p) (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)) := by
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  apply (integrable_const ((wrappedScalarUpper ell s)^m)).mono'
    (wrappedWordReal_measurable ell s p).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun u => by
    rw [Real.norm_of_nonneg (wrappedWordReal_pos hL hs p u).le]
    exact (wrappedWordReal_mem_Icc hL hs p u).2)

def wrappedA20Tail (m : ℕ) (ell : ℝ) (s : ℝ≥0) (w : ℝ) : ℝ :=
  2*exp (-(w/2)^2/(2*(m:ℝ)*((‖log (wrappedScalarUpper ell s)-log (wrappedScalarLower ell s)‖₊/2)^2:ℝ≥0)))

theorem wrapped_empirical_below_information {ell w eta : ℝ} (hL : 0 < ell)
    {s : ℝ≥0} (hs : 0 < s) (p : Euc m) (hn : 0 < n) (hw : 0 ≤ w) (he : 0 < eta)
    (hBelow : log (n:ℝ) < informationMean (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell))
      (wrappedWordReal ell s p)-w) :
    let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let W := wrappedWordReal ell s p
    (iidLaw mu n).real {U | eta < likelihoodAverage W n U} ≤ exp (-w/2)+wrappedA20Tail m ell s w/eta := by
  intro mu W
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let nu := weightedLaw mu W
  let _ : IsProbabilityMeasure nu := weightedLaw_isProbabilityMeasure mu (wrapped_word_integrable hL hs p)
    (fun u => (wrappedWordReal_pos hL hs p u).le) (wrappedWordReal_phase_mean hL hs p)
  let I := informationMean mu W
  have hTail : nu.real {u | log (W u) ≤ I-w/2} ≤ wrappedA20Tail m ell s w := by
    refine (measureReal_mono (μ:=nu) (s₂:={u | w/2 ≤ |log (W u)-I|}) (fun u hu => ?_)).trans
      (wrapped_word_information_two_sided hL hs p (div_nonneg hw (by norm_num)))
    have h : log (W u) ≤ I-w/2 := hu
    simp only [Set.mem_ofPred_eq]
    exact (by linarith : w/2 ≤ -(log (W u)-I)).trans (neg_le_abs _)
  have H := below_cutoff mu (wrappedWordReal_measurable ell s p) (wrapped_word_integrable hL hs p)
    (wrappedWordReal_pos hL hs p) (wrappedWordReal_phase_mean hL hs p) hn he hBelow
  exact H.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hTail he.le))

theorem wrapped_empirical_above_information {ell w eta : ℝ} (hL : 0 < ell)
    {s : ℝ≥0} (hs : 0 < s) (p : Euc m) (hn : 0 < n) (hw : 0 ≤ w) (he : 0 < eta)
    (hAbove : informationMean (Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell))
      (wrappedWordReal ell s p)+w < log (n:ℝ)) :
    let mu := Measure.pi (fun _ : Fin m => wrappedPhaseLaw ell)
    let W := wrappedWordReal ell s p
    (iidLaw mu n).real {U | eta < |likelihoodAverage W n U-1| ∨
        eta < ‖weightedAverage W (wrappedUnitGradient ell s p) n U‖}
      ≤ 2*((exp (-w/4)+2*wrappedA20Tail m ell s w)/eta) := by
  intro mu W
  let _ : IsProbabilityMeasure (wrappedPhaseLaw ell) := wrappedPhaseLaw_probability hL
  let _ : IsProbabilityMeasure mu := by unfold mu; infer_instance
  let nu := weightedLaw mu W
  have hWp := wrappedWordReal_pos hL hs p
  have hWm := wrappedWordReal_measurable ell s p
  have hWi := wrapped_word_integrable hL hs p
  have hW1 := wrappedWordReal_phase_mean hL hs p
  let _ : IsProbabilityMeasure nu := weightedLaw_isProbabilityMeasure mu hWi (fun u => (hWp u).le) hW1
  let I := informationMean mu W
  let V := wrappedUnitGradient ell s p
  let cap := exp (I+w/2)
  have hTail : nu.real {u | I+w/2 < log (W u)} ≤ wrappedA20Tail m ell s w := by
    refine (measureReal_mono (μ:=nu) (s₂:={u | w/2 ≤ |log (W u)-I|}) (fun u hu => ?_)).trans
      (wrapped_word_information_two_sided hL hs p (div_nonneg hw (by norm_num)))
    have h : I+w/2 < log (W u) := hu
    simp only [Set.mem_ofPred_eq]
    exact (by linarith : w/2 ≤ log (W u)-I).trans (le_abs_self _)
  have hR : sqrt (cap/(n:ℝ)) ≤ exp (-w/4) := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.2 hn
    have hRatio : cap/(n:ℝ) ≤ exp (-w/2) := by
      apply (div_le_iff₀ hn').2
      calc
        _ = exp (-w/2)*exp (I+w) := by unfold cap; rw [← exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((exp_lt_exp.2 hAbove).le.trans_eq (exp_log hn')) (exp_nonneg _)
    exact (sqrt_le_sqrt hRatio).trans_eq (by rw [← exp_half]; congr 1; ring)
  have hEv : {u | cap<W u}={u | I+w/2<log (W u)} := by
    ext u
    exact (lt_log_iff_exp_lt (hWp u)).symm
  have hVal : (∫ U, |likelihoodAverage W n U-1| ∂iidLaw mu n) ≤
      exp (-w/4)+2*wrappedA20Tail m ell s w := by
    have H := likelihoodAverage_deviation_above_cutoff mu hWm hWi hWp hW1 hn (exp_pos (I+w/2))
    change _ ≤ sqrt (cap/(n:ℝ))+2*nu.real {u | cap<W u} at H
    rw [hEv] at H
    exact H.trans (add_le_add hR (mul_le_mul_of_nonneg_left hTail (by norm_num)))
  have hGrad : (∫ U, ‖weightedAverage W V n U‖ ∂iidLaw mu n) ≤
      exp (-w/4)+2*wrappedA20Tail m ell s w :=
    (above_cutoff mu hWm hWi hWp hW1 (wrappedUnitGradient_measurable ell s p)
      (wrappedUnitGradient_norm_le hL hs p) (wrappedUnitGradient_tilted_mean_zero hL hs p) hn hAbove).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTail (by norm_num)))
  let l := fun U => |likelihoodAverage W n U-1|
  let g := fun U => ‖weightedAverage W V n U‖
  let P := iidLaw mu n
  have hLi : Integrable l P := ((integrable_likelihoodAverage mu hWi n).sub (integrable_const 1)).abs
  have hGi : Integrable g P :=
    (integrable_weightedAverage mu hWi (fun u => (hWp u).le)
      (wrappedUnitGradient_measurable ell s p) (wrappedUnitGradient_norm_le hL hs p) n).norm
  have hAux (f : (Fin n → Fin m → ℝ) → ℝ) (h0 : ∀ u, 0 ≤ f u) (hi : Integrable f P)
      (hU : (∫ u, f u ∂P) ≤ exp (-w/4)+2*wrappedA20Tail m ell s w) :
      P.real {u | eta < f u} ≤ (exp (-w/4)+2*wrappedA20Tail m ell s w)/eta := by
    refine (measureReal_mono (μ:=P) (s₂:={u | eta ≤ f u}) (fun u hu => (show eta<f u from hu).le)).trans ?_
    have H := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall h0) hi eta).trans hU
    exact (le_div_iff₀ he).2 (by simpa only [mul_comm] using H)
  change P.real {U | eta < l U ∨ eta < g U} ≤ _
  rw [show {U | eta < l U ∨ eta < g U}={U | eta < l U}∪{U | eta < g U} by rfl]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (hAux l (fun _ => abs_nonneg _) hLi hVal)
      (hAux g (fun _ => norm_nonneg _) hGi hGrad)).trans_eq (by ring))

end
end DiffusionLower.Revision20261203
