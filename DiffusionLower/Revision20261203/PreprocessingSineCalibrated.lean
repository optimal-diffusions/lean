import DiffusionLower.Revision20261203.PreprocessingSineAbsoluteScales
import DiffusionLower.Revision20261203.PreprocessingSineFreshRate

/-! Concrete calibration for the frequency-grid count and the pointwise
score bound of the very-small-smoothing example. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2800000

def sineAbsCutoffLip : ℝ := Classical.choose cutoff_exists_absolute_lipschitz

theorem sineAbsCutoffLip_spec :
    0≤sineAbsCutoffLip ∧ ∀ x y, |Dense.cutoff x-Dense.cutoff y|≤sineAbsCutoffLip*|x-y| :=
  Classical.choose_spec cutoff_exists_absolute_lipschitz

def sinePaperA (r : ℕ) (η : ℝ) : ℝ := sineAbsScale r η sineAbsCutoffLip
def sinePaperH (r : ℕ) : ℝ := sineAbsMask r
def sinePaperT (r : ℕ) (η : ℝ) : ℝ := sineAbsT r η sineAbsCutoffLip
def sinePaperM (r : ℕ) (η : ℝ) : ℝ := sineAbsMinFreq r η sineAbsCutoffLip
def sinePaperB (r : ℕ) (η : ℝ) : ℝ := 1024*sqrt (log (sinePaperA r η))/η
def sinePaperK (r : ℕ) (η δ : ℝ) : ℕ :=
  sineCalibratedGridCount (sinePaperM r η) (sinePaperB r η) δ

theorem sinePaperA_bounds (r : ℕ) {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    (64:ℝ)/η≤sinePaperA r η ∧ 40*((r:ℝ)+1)≤sinePaperA r η := by
  have hR : 1≤(r:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have hP : 1≤((r:ℝ)+1)^2 := one_le_pow₀ hR
  have hL : 1≤1+sineAbsCutoffLip := by linarith only [sineAbsCutoffLip_spec.1]
  unfold sinePaperA sineAbsScale
  push_cast
  constructor
  · apply (div_le_div_iff_of_pos_right hη).2
    have H := one_le_mul_of_one_le_of_one_le hL hP
    nlinarith only [H]
  · apply (le_div_iff₀ hη).2
    have H : (r:ℝ)+1≤((r:ℝ)+1)^2 := by
      simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hR (show (0:ℝ)≤(r:ℝ)+1 by linarith only [hR])
    have J := mul_le_mul_of_nonneg_left H (by linarith only [hL] : 0≤1+sineAbsCutoffLip)
    have K := mul_le_mul_of_nonneg_right hL (by linarith only [hR] : 0≤(r:ℝ)+1)
    have M := mul_le_mul_of_nonneg_right hη1 (by linarith only [hR] : 0≤40*((r:ℝ)+1))
    nlinarith only [J,K,M,hR]

theorem sinePaperB_ge_primitive (r : ℕ) {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    sineAbsSpacing η≤sinePaperB r η := by
  have hA : (64:ℝ)/η≤sinePaperA r η := (sinePaperA_bounds r hη hη1).1
  have h64 : 64≤(64:ℝ)/η := (le_div_iff₀ hη).2 (by linarith only [hη1])
  have hLog : log (64/η)≤log (sinePaperA r η) := log_le_log (by positivity) hA
  have hc : 1≤log (sinePaperA r η) := by
    have hExp : exp 1≤(64:ℝ) := exp_one_lt_d9.le.trans (by norm_num)
    rw [← log_exp 1]
    exact log_le_log (exp_pos _) (hExp.trans (h64.trans hA))
  have hS : 1≤sqrt (log (sinePaperA r η)) := by simpa only [sqrt_one] using sqrt_le_sqrt hc
  have hR : sqrt (log (64/η))≤sqrt (log (sinePaperA r η)) := sqrt_le_sqrt hLog
  unfold sineAbsSpacing sineAbsHi sineAbsLo sinePaperB
  field_simp [hη.ne']
  linarith only [hη1,hS,hR]

theorem sinePaper_frequency_and_strip (r : ℕ) {η δ : ℝ}
    (hη : 0<η) (hη1 : η≤1) (hδ : 0<δ) (hD : 10*sinePaperM r η*sqrt δ≤1) :
    0<sinePaperK r η δ ∧
      (r:ℝ)*sqrt δ≤1/400 ∧
      (∀ i : Fin (sinePaperK r η δ),
        3≤sinePaperM r η*sinePaperB r η^(i:ℕ) ∧
        δ*(sinePaperM r η*sinePaperB r η^(i:ℕ))^2≤1/100) := by
  have hA := (sinePaperA_bounds r hη hη1).2
  have hM : 4000*(r:ℝ)≤sinePaperM r η := by
    change 4000*(r:ℝ)≤(sinePaperA r η)^2
    have hSq : (40*((r:ℝ)+1))^2≤(sinePaperA r η)^2 :=
      (sq_le_sq₀ (by positivity) (by linarith only [hA,Nat.cast_nonneg (α:=ℝ) r])).2 hA
    nlinarith only [hSq,sq_nonneg ((r:ℝ)-1/4)]
  have hm3 : 3≤sinePaperM r η := by
    change 3≤(sinePaperA r η)^2
    have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤40)
      (by linarith only [hA,Nat.cast_nonneg (α:=ℝ) r])).2
      (show 40≤sinePaperA r η by linarith only [hA,Nat.cast_nonneg (α:=ℝ) r])
    linarith only [h]
  have H := sine_abs_scale_numeric r hη hη1 sineAbsCutoffLip_spec.1
  dsimp only at H
  have hB : 1<sinePaperB r η := H.2.2.2.2.2.2.2.1.trans_le (sinePaperB_ge_primitive r hη hη1)
  refine ⟨by unfold sinePaperK sineCalibratedGridCount; omega,?_,fun i => ⟨?_,?_⟩⟩
  · have hp := (mul_le_mul_of_nonneg_right hM (sqrt_nonneg δ))
    nlinarith only [hp,hD]
  · exact hm3.trans ((mul_one _).symm.le.trans
      (mul_le_mul_of_nonneg_left (one_le_pow₀ hB.le) (by linarith only [hm3])))
  · exact sineCalibratedGrid_frequency_terminal (by linarith only [hm3]) hB hδ hD i

theorem sinePaper_true_score_calibrated {r : ℕ} {η δ : ℝ} (hη : 0<η) (hη1 : η≤1)
    (books : SineBooks r (sinePaperK r η δ)) {t : ℝ} (ht : 0<t) (y : Euc (r+1)) :
    sqrt t*‖sinePhysicalField (sinePaperH r) (sinePaperT r η) (sineAbsLo η) (sineAbsHi η)
      (sinePaperM r η) (sinePaperB r η) books t y -
      exactScore (physicalSinePrior (sinePaperH r) (fun j => (books j).1)
        (fun j => sinePaperM r η*sinePaperB r η^((books j).2:ℕ))) t y‖≤η := by
  have H := sine_abs_scale_numeric r hη hη1 sineAbsCutoffLip_spec.1
  dsimp only at H
  obtain ⟨_,hh,hT,hT1,hM,hLo,hHi,hB,_,_,hEarly,hLate⟩ := H
  have hb := hB.trans_le (sinePaperB_ge_primitive r hη hη1)
  exact sinePhysicalField_pointwise_scaled_from_numeric_calibration hh hT hT1 hLo hHi
    (zero_le_one.trans hM) hb.le sineAbsCutoffLip_spec.1 sineAbsCutoffLip_spec.2
    hEarly hLate books ht y

end
end DiffusionLower.Revision20261203
