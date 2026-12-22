import DiffusionLower.Revision20261203.PreprocessingLabeledRiskCalibration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absolute calibration for the moderate labeled family. The ambient
dimension is r+m (r=m or m+1), while the number of dense clouds and
public labels are selected independently by their own exponential
rates. All tail tests are simultaneous and uniform in the two
accuracies, the terminal variance, and the prepaid budget. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3200000

open Dense.Revised (κ kappa_pos cloudCount A₀)

def labeledAbsT : ℝ := 1+64/κ
def labeledAbsB : ℝ := κ/16
def labeledAbsRate : ℝ := min (log (41/40:ℝ)) (min (1/(1024*labeledAbsT)) (κ/1024))/16
def labeledPublicSize (m : ℕ) : ℕ := ⌊exp (8*labeledAbsRate*m)⌋₊

theorem labeledAbsT_ge_one : 1≤labeledAbsT := by
  unfold labeledAbsT
  have h := div_nonneg (by norm_num : (0:ℝ)≤64) kappa_pos.le
  linarith only [h]
theorem labeledAbsT_pos : 0<labeledAbsT := zero_lt_one.trans_le labeledAbsT_ge_one
theorem labeledAbsRate_pos : 0<labeledAbsRate := by
  unfold labeledAbsRate
  exact div_pos (lt_min (log_pos (by norm_num)) (lt_min
    (one_div_pos.2 (mul_pos (by norm_num) labeledAbsT_pos))
    (div_pos kappa_pos (by norm_num)))) (by norm_num)
theorem labeledAbsRate_log : 16*labeledAbsRate≤log (41/40:ℝ) := by
  unfold labeledAbsRate
  calc
    _ = min (log (41/40:ℝ)) (min (1/(1024*labeledAbsT)) (κ/1024)) := by ring
    _ ≤ _ := min_le_left _ _
theorem labeledAbsRate_time : 16*labeledAbsRate≤1/(1024*labeledAbsT) := by
  unfold labeledAbsRate
  calc
    _ = min (log (41/40:ℝ)) (min (1/(1024*labeledAbsT)) (κ/1024)) := by ring
    _ ≤ _ := (min_le_right _ _).trans (min_le_left _ _)
theorem labeledAbsRate_book : 16*labeledAbsRate≤κ/1024 := by
  unfold labeledAbsRate
  calc
    _ = min (log (41/40:ℝ)) (min (1/(1024*labeledAbsT)) (κ/1024)) := by ring
    _ ≤ _ := (min_le_right _ _).trans (min_le_right _ _)

theorem labeled_large_dimension_uniform :
    ∃ m₀ : ℕ, 1≤m₀ ∧ ∀ m≥m₀,
      8*log 2≤κ*(m:ℝ) ∧
      16*(24*Dense.Revised.cloudRatio)^2*(m:ℝ)^2≤A₀^2*exp (κ*(m:ℝ)/16) ∧
      log (8:ℝ)≤5*labeledAbsRate*m ∧
      8*(m:ℝ)*exp (-(10*labeledAbsRate*m))≤3/4 := by
  obtain ⟨mD,hmD,hDense⟩ := Dense.Revised.exists_dense_dimension_threshold
  have hR := labeledAbsRate_pos
  have hE := (isLittleO_pow_exp_pos_mul_atTop 1 (by positivity : 0<10*labeledAbsRate)).bound
    (by norm_num : (0:ℝ)<3/32)
  have hN := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hE
  obtain ⟨p,hp⟩ := eventually_atTop.1 hN
  obtain ⟨l,hl⟩ := exists_nat_ge (log (8:ℝ)/(5*labeledAbsRate))
  let m₀ := max mD (max p l)
  refine ⟨m₀,hmD.trans (le_max_left _ _),fun m hm => ?_⟩
  have hM0 : mD≤m := (le_max_left _ _).trans hm
  have hP0 : p≤m := ((le_max_left _ _).trans (le_max_right mD _)).trans hm
  have hL0 : l≤m := ((le_max_right _ _).trans (le_max_right mD _)).trans hm
  obtain ⟨hD,_,hD'⟩ := hDense m hM0
  have hl' : (l:ℝ)≤m := by exact_mod_cast hL0
  have hExp : (m:ℝ)≤(3/32:ℝ)*exp (10*labeledAbsRate*m) := by
    have H := hp m hP0
    simpa only [pow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),
      abs_of_pos (exp_pos _),mul_assoc] using H
  refine ⟨hD,hD',?_,?_⟩
  · have H := (div_le_iff₀ (by positivity : 0<5*labeledAbsRate)).1 (hl.trans hl')
    simpa only [mul_comm] using H
  · rw [exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).2
    linarith only [hExp]

theorem labeled_public_size_bounds {m : ℕ} (hM : log (8:ℝ)≤5*labeledAbsRate*m) :
    0<labeledPublicSize m ∧ (labeledPublicSize m:ℝ)≤(41/40:ℝ)^m ∧
      exp (3*labeledAbsRate*m)≤(labeledPublicSize m:ℝ)/4 := by
  let c := labeledAbsRate
  let z := exp (8*c*m)
  have hc : 0<c := labeledAbsRate_pos
  have hA : 8≤exp (5*c*m) := by
    rw [← exp_log (by norm_num : (0:ℝ)<8)]
    exact exp_le_exp.2 (show log (8:ℝ)≤5*c*m from hM)
  have hB : 1≤exp (3*c*m) := one_le_exp (by positivity)
  have hZ : z=exp (3*c*m)*exp (5*c*m) := by
    rw [← exp_add]; unfold z; congr 1; ring
  have hZ8 : 8≤z := by
    rw [hZ]
    exact (mul_le_mul hB hA (by norm_num) (exp_nonneg _)).trans_eq' (one_mul _)
  have hZ2 : z/2≤(⌊z⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one z,hZ8]
  have hn : 0<labeledPublicSize m := by
    have H : 0<(⌊z⌋₊:ℝ) := (by linarith only [hZ8] : 0<z/2).trans_le hZ2
    exact_mod_cast H
  refine ⟨hn,(Nat.floor_le (exp_nonneg _)).trans ?_,?_⟩
  · change z≤(41/40:ℝ)^m
    rw [← exp_log (by norm_num : (0:ℝ)<41/40),← exp_nat_mul]
    apply exp_le_exp.2
    have H := mul_le_mul_of_nonneg_right labeledAbsRate_log (Nat.cast_nonneg m)
    have H' := mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) m)
    change 8*labeledAbsRate*(m:ℝ)≤(m:ℝ)*log (41/40:ℝ)
    nlinarith only [H,H']
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).2
    refine le_trans ?_ hZ2
    rw [hZ]
    have H := mul_le_mul_of_nonneg_left hA (exp_nonneg (3*c*m))
    linarith only [H]

theorem labeled_calibrated_private_book_retention {m : ℕ} {β : ℝ}
    (hm : 0<m) (hM : 8*log 2≤κ*(m:ℝ)) (hb : 0<β) (hb1 : β≤1)
    (hTail : exp (-labeledAbsB*m/4)≤1/2) :
    (1/2:ℝ≥0∞) ≤ Dense.Revised.bookLaw m (cloudCount κ m)
      (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB) := by
  let M := cloudCount κ m
  have hM1 : 1≤M := Dense.Revised.cloudCount_pos kappa_pos hM
  let n : ℕ := 2^M
  have hn : 0<n := by unfold n; positivity
  have hN (i : Fin M) : n≤Dense.cloudSize M i := by
    unfold n Dense.cloudSize
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnE : exp (labeledAbsB*m)≤(n:ℝ) := by
    unfold n
    rw [Nat.cast_pow,Nat.cast_ofNat,← exp_log (by norm_num : (0:ℝ)<2),← exp_nat_mul]
    apply exp_le_exp.2
    have H := (div_le_iff₀ (by positivity : 0<8*log 2)).1
      (Dense.Revised.cloudCount_lower kappa_pos hM)
    have H0 := mul_nonneg kappa_pos.le (Nat.cast_nonneg (α:=ℝ) m)
    unfold labeledAbsB M
    nlinarith only [H,H0]
  have hT : 3/(2*labeledAbsT)≤labeledAbsB/2 := by
    apply (div_le_iff₀ (by positivity [labeledAbsT_pos] : 0<2*labeledAbsT)).2
    have H : κ*labeledAbsT=κ+64 := by unfold labeledAbsT; field_simp [kappa_pos.ne']
    unfold labeledAbsB
    nlinarith only [H,kappa_pos]
  exact dense_book_retainedLaw_half_mass hm hM1 hb hb1 labeledAbsT_pos hn hN hnE hT hTail

end
end DiffusionLower.Revision20261203
