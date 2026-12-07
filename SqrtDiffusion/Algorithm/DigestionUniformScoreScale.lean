import SqrtDiffusion.Algorithm.DigestionUniformSourceLedger
import SqrtDiffusion.Algorithm.DigestionTerminalAbsorption

/-! The learned score loss pays a length-weighted coefficient. The
revised selector contributes ell³/eta and the revised predictor at
most ell⁴/eta before summing the genuine dyadic interval lengths. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

def nativeBankFactor (κ cSigma : ℝ) : ℝ :=
  (1+Real.exp (2+64*κ))*576/cSigma^2

def nativePredictorFactor (P cSigma : ℝ) : ℝ :=
  ((1024:ℝ)^2+Real.exp 2*(256:ℝ)^2*P)/(4*cSigma)

theorem native_fixed_bank_coeff_identity {κ e η cSigma : ℝ}
    (he : 0 < e) (hη : 0 < η) (hσ : 0 < cSigma) :
    (1+Real.exp (2+64*κ))*576*e/(η*(cSigma/e)^2) =
      nativeBankFactor κ cSigma*e^3/η := by
  unfold nativeBankFactor
  field_simp

theorem native_predictor_coeff_identity {e η cSigma Csp : ℝ} {np : ℕ}
    (he : 0 ≤ e) (hη : 0 < η) (hσ : 0 < cSigma) (hsp : 0 < Csp) :
    let L₁ := e/Csp
    let ch := 4*cSigma/Csp
    ENNReal.ofReal (L₁/((1/1024:ℝ)^2*η*ch)) +
      (np:ℝ≥0∞)*ENNReal.ofReal (Real.exp 2)*ENNReal.ofReal (L₁/((1/256:ℝ)^2*η*ch)) =
      ENNReal.ofReal (nativePredictorFactor np cSigma*e/η) := by
  intro L₁ ch
  have hL₁ : 0 ≤ L₁ := div_nonneg he hsp.le
  have hch : 0 < ch := by unfold ch; positivity
  rw [← ENNReal.ofReal_natCast np, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold nativePredictorFactor L₁ ch
  field_simp

theorem native_source_coefficients_le {e η κ cSigma P : ℝ} {np : ℕ}
    (he : 1 ≤ e) (hη : 0 < η) (hσ : 0 < cSigma) (_hP : 0 ≤ P)
    (hCells : (np:ℝ) ≤ P*e^3) :
    nativeBankFactor κ cSigma*e^3/η + nativePredictorFactor np cSigma*e/η ≤
      (nativeBankFactor κ cSigma+nativePredictorFactor P cSigma)*e^4/η := by
  have he₀ : 0 ≤ e := zero_le_one.trans he
  have hBank : 0 ≤ nativeBankFactor κ cSigma := by unfold nativeBankFactor; positivity
  have hp := le_mul_of_one_le_right (pow_nonneg he₀ 3) he
  have hs : nativeBankFactor κ cSigma*e^3 ≤ nativeBankFactor κ cSigma*e^4 := by
    have h := mul_le_mul_of_nonneg_left hp hBank
    nlinarith only [h]
  have hh : (1024:ℝ)^2 ≤ (1024:ℝ)^2*e^3 :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ he)
  have hPred : nativePredictorFactor np cSigma ≤ nativePredictorFactor P cSigma*e^3 := by
    unfold nativePredictorFactor
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := mul_le_mul_of_nonneg_left hCells
      (show 0 ≤ Real.exp 2*(256:ℝ)^2 from by positivity)
    nlinarith only [h,hh]
  have hPr := mul_le_mul_of_nonneg_right hPred he₀
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [hs,hPr]) hη.le

/-- Use the same finite candidate ledger to dominate both the actual bad-row
count and the cap bank error. A single universal reserve pays both; there
is no assumption relating dimension and eta. -/
theorem native_combined_score_reserve {L C η T κ cSigma P : ℝ} {np J : ℕ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hL : (1/2:ℝ) ≤ L)
    (hC : 1 ≤ C) (he : 1 ≤ C*L) (ht : 0 ≤ T) (htL : T ≤ L)
    (hJ : (J:ℝ)+1 ≤ 3*C*L) (hσ : 0 < cSigma) (hP : 0 ≤ P)
    (hCells : (np:ℝ) ≤ P*(C*L)^3)
    (hReserve : 4096+60*(nativeBankFactor κ cSigma+nativePredictorFactor P cSigma) ≤ C) :
    let e := C*L
    let S := nativeBankFactor κ cSigma*e^3/η
    let B := nativePredictorFactor np cSigma*e/η
    let G := globalNativeScore J T S B
    8*(4*(1+η)^2/η)*T+16*G+4*G ≤ e^6/η := by
  intro e S B G
  let A := nativeBankFactor κ cSigma+nativePredictorFactor P cSigma
  have hA : 0 ≤ A := by unfold A nativeBankFactor nativePredictorFactor; positivity
  have hSB : S+B ≤ A*e^4/η := native_source_coefficients_le he hη hσ hP hCells
  have hW : 0 ≤ ((J:ℝ)+1)*T := by positivity
  have hHist : 16*G+4*G ≤ (20*A)*e^4*((J:ℝ)+1)*T/η := by
    calc
      _ = (20*(((J:ℝ)+1)*T))*(S+B) := by unfold G globalNativeScore; ring
      _ ≤ (20*(((J:ℝ)+1)*T))*(A*e^4/η) :=
        mul_le_mul_of_nonneg_left hSB (by positivity)
      _ = _ := by ring
  have hReserve' : 4096+60*A ≤ C := hReserve
  exact terminal_drift_absorbs hη hη1 hL hC ht htL hJ
    (by positivity : 0 ≤ 20*A) (by norm_num : (0:ℝ) ≤ 3) le_rfl hHist
    (by linarith only [hReserve'])

end SqrtDiffusion.Algorithm.Digestion
