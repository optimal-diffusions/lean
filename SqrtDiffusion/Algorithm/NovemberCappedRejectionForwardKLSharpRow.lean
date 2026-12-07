import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpPoisson
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpTrace

/-! Poisson stopping bounds lifted to the literal product of all proposal,
factor and coin coordinates in each finite raw-score row. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
open MeasureTheory ProbabilityTheory SqrtDiffusion.Simulation
open scoped ENNReal NNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
open CCDR
variable {d n R : ℕ}

def poissonArrayOfRow (w : Fin R → AttemptTape d n) := packFiniteAttemptArray R (fun j => (w j).2.1)

theorem row_preserves_poissonArray (d n R : ℕ) :
    MeasurePreserving (poissonArrayOfRow (d:=d) (R:=R) (n:=n))
      (Measure.pi (fun _ : Fin R => attemptLaw d n 1)) (attemptArrayLaw (poissonMeasure 2) R) := by
  have hn := measurePreserving_pi (fun _ : Fin R => attemptLaw d n 1) (fun _ => poissonMeasure 2)
    (fun _ => attemptLaw_preserving_count d n)
  exact ((⟨measurable_packFiniteAttemptArray R,pi_map_packFiniteAttemptArray (poissonMeasure 2) R⟩ :
    MeasurePreserving (packFiniteAttemptArray (Ω:=ℕ) R) (Measure.pi (fun _ : Fin R => poissonMeasure 2))
      (attemptArrayLaw (poissonMeasure 2) R))).comp hn

theorem firstZeroCost_eq_poissonEnvelope (R : ℕ) (j : Fin R → ℕ) :
    firstZeroCost R j=poissonPaidEnvelope R (packFiniteAttemptArray R j) := by
  induction R with
  | zero => rfl
  | succ R ih =>
    simp only [firstZeroCost,packFiniteAttemptArray,poissonPaidEnvelope,ih]; rfl

theorem rowTapeCost_eq_poissonEnvelope (w : Fin R → AttemptTape d n) :
    rowTapeCost w = poissonPaidEnvelope R (poissonArrayOfRow w)+1 := by
  exact congrArg (·+1) (firstZeroCost_eq_poissonEnvelope R _)

def sharpRowMean : ℝ := 2/poissonPaidRate+1
def sharpRowExpCoeff : ℝ := Real.log 2+poissonPaidRate

theorem sharpRowMean_pos : 0 < sharpRowMean := by
  unfold sharpRowMean
  have h := poissonPaidRate_pos
  positivity

theorem sharpRowExpCoeff_pos : 0 < sharpRowExpCoeff :=
  add_pos (Real.log_pos (by norm_num)) poissonPaidRate_pos

theorem rowTapeCost_mean_bound (d R n : ℕ) :
    (∫⁻ w, (rowTapeCost w : ℝ≥0∞) ∂Measure.pi (fun _ : Fin R => attemptLaw d n 1)) ≤
      ENNReal.ofReal sharpRowMean := by
  let F := fun a => (poissonPaidEnvelope R a : ℝ≥0∞)+1
  have hM := measurable_poissonPaidEnvelope R
  have hF : Measurable F := by dsimp only [F]; fun_prop
  calc
    _ = ∫⁻ a, F a ∂attemptArrayLaw (poissonMeasure 2) R := by
      rw [←(row_preserves_poissonArray d n R).lintegral_comp hF]
      simp only [rowTapeCost_eq_poissonEnvelope,Nat.cast_add,Nat.cast_one,F]
    _ = (∫⁻ a, (poissonPaidEnvelope R a : ℝ≥0∞) ∂attemptArrayLaw (poissonMeasure 2) R)+1 := by
      dsimp only [F]
      rw [lintegral_add_right _ measurable_const]
      simp
    _ ≤ ENNReal.ofReal (2/poissonPaidRate)+1 := add_le_add (poissonPaidEnvelope_mean_bound R) le_rfl
    _ = _ := by
      have hp := poissonPaidRate_pos
      rw [sharpRowMean,ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_one]

theorem rowTapeCost_exp_bound (d R n : ℕ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (poissonPaidRate*(rowTapeCost w : ℝ)))
      ∂Measure.pi (fun _ : Fin R => attemptLaw d n 1)) ≤ ENNReal.ofReal (Real.exp sharpRowExpCoeff) := by
  let G := fun a => ENNReal.ofReal (Real.exp (poissonPaidRate * (poissonPaidEnvelope R a : ℝ)))
  let c := ENNReal.ofReal (Real.exp poissonPaidRate)
  have hM := measurable_poissonPaidEnvelope R
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hp : Real.exp sharpRowExpCoeff = 2*Real.exp poissonPaidRate := by
    rw [sharpRowExpCoeff,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
  calc
    _ = ∫⁻ a, G a*c ∂attemptArrayLaw (poissonMeasure 2) R := by
      rw [←(row_preserves_poissonArray d n R).lintegral_comp (hG.mul_const c)]
      simp only [rowTapeCost_eq_poissonEnvelope,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le,G,c]
    _ = (∫⁻ a, G a ∂attemptArrayLaw (poissonMeasure 2) R)*c := lintegral_mul_const c hG
    _ ≤ 2*c := mul_le_mul_left (poissonPaidEnvelope_exp_bound R) _
    _ = _ := by rw [hp,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
