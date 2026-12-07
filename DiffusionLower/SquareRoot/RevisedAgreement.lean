import DiffusionLower.SquareRoot.RevisedFamily
import DiffusionLower.SquareRoot.RevisedWindowCalibration

/-! Uniform agreement for *every* reference query, not just hard-input draws. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.SquareRoot.Revised

theorem cloud_revealing_probability_le_outside {m N : ℕ} (hm : 4 ≤ m) (hN : 0 < N)
    {esc t : ℝ} (he : 0 < esc) (he1 : esc ≤ 1)
    (x : Euc m) (houtside : width m esc windowConstant <
      |Real.log N - wordInformationCenter m t x|) :
    (cloudLaw m N).real {S | (t,x) ∈ revealingSet S esc} ≤ ((m:ℝ)^2)⁻¹ := by
  have := isProbabilityMeasure_cloudLaw (N:=N) (show 1 ≤ m by omega)
  by_cases ht : (1:ℝ)/2 < t
  · have hw := (publicWidth_reserves hm he he1).1
    have hwpos : 0 < width m esc windowConstant := by linarith
    have hcut := cloud_revealing_outside_window (show 1 ≤ m by omega) hN he ht hwpos x
    have hcal := numerical_offWindow hm he he1 ht
    rcases lt_abs.mp houtside with hlarge | hsmall
    · exact (hcut.2 (by linarith)).trans hcal.2
    · exact (hcut.1 (by linarith)).trans hcal.1
  · have hs : {S : Cloud m N | (t,x) ∈ revealingSet S esc} = ∅ := by
      ext S
      simp only [revealingSet,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and]
      exact fun h => (ht h).elim
    rw [hs]
    simp

private theorem count_le_dimension_sq {m : ℕ} {κ w : ℝ}
    (hm : 4 ≤ m) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hw : 1 ≤ w) :
    (count m κ w : ℝ) ≤ (m:ℝ)^2 := by
  have hmR : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hratio : κ*(m:ℝ)/(4*w) ≤ (m:ℝ)/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*w)).2
    have h : κ*(m:ℝ) ≤ m := mul_le_of_le_one_left (by positivity) hκ1
    have hh : (m:ℝ) ≤ (m:ℝ)*w := le_mul_of_one_le_right (by positivity) hw
    nlinarith only [h,hh]
  simp only [count,Nat.cast_add,Nat.cast_one]
  have hf := (Nat.floor_le (by positivity : 0 ≤ κ*(m:ℝ)/(4*w))).trans hratio
  nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith)
    (show 0 ≤ (m:ℝ) by positivity)]

/-- Exact finite-size prior: only one conditional word book can have probable
disagreement at a fixed reference query. This includes n=1 and extreme esc. -/
theorem hidden_revealing_probability_real_le {m : ℕ} (hm : 4 ≤ m)
    {esc κ : ℝ} (he : 0 < esc) (he1 : esc ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (q : Query m) :
    let w := width m esc windowConstant
    (hiddenLaw m κ w).real {h | q ∈ hiddenRevealingSet h esc} ≤ 2/(count m κ w : ℝ) := by
  classical
  dsimp only
  let w := width m esc windowConstant
  let I := wordInformationCenter m q.1 q.2
  let k := count m κ w
  have hm1 : 1 ≤ m := by omega
  have hw : 1 ≤ w := (publicWidth_reserves hm he he1).1
  have hk0 : (0:ℝ) < k := by exact_mod_cast count_pos m κ w
  have hs : MeasurableSet {h : Hidden m κ w | q ∈ hiddenRevealingSet h esc} :=
    (measurableSet_joint_hiddenRevealingSet hm1 esc).preimage
      (show Measurable (fun h : Hidden m κ w => (h,q)) from by fun_prop)
  let critical : Finset (Fin k) := Finset.univ.filter
    (fun ell => |Real.log (size w ell)-I| ≤ w)
  have hcard : critical.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact literal_window_unique hw (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hnodal (ell : Fin k) :
      (cloudLaw m (size w ell)).real {S | q ∈ revealingSet S esc} ≤
        (if ell ∈ critical then 1 else 0)+((m:ℝ)^2)⁻¹ := by
    let _ := isProbabilityMeasure_cloudLaw (N := size w ell) hm1
    by_cases hc : ell ∈ critical
    · simp only [hc,ite_true]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (by positivity))
    · simp only [hc,ite_false,zero_add]
      apply cloud_revealing_probability_le_outside hm (SquareRoot.cloudSize_pos (by linarith) ell) he he1
      exact lt_of_not_ge (fun hh => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
  have hsum : (∑ ell : Fin k, (cloudLaw m (size w ell)).real
      {S | q ∈ revealingSet S esc}) ≤ 1+(k:ℝ)*((m:ℝ)^2)⁻¹ := by
    calc
      _ ≤ ∑ ell : Fin k, ((if ell ∈ critical then 1 else 0)+((m:ℝ)^2)⁻¹) :=
        Finset.sum_le_sum (fun ell _ => hnodal ell)
      _ = (critical.card:ℝ)+(k:ℝ)*((m:ℝ)^2)⁻¹ := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ _ := add_le_add (by exact_mod_cast hcard) le_rfl
  change (hiddenLaw m κ w).real {h | q ∈ hiddenRevealingSet h esc} ≤ 2/(k:ℝ)
  rw [hiddenLaw_real_apply hm1 hs,← Finset.mul_sum]
  have hkbound : (k:ℝ) ≤ (m:ℝ)^2 := count_le_dimension_sq hm hκ hκ1 hw
  have hinv : ((m:ℝ)^2)⁻¹ ≤ (k:ℝ)⁻¹ := inv_anti₀ hk0 hkbound
  calc
    _ ≤ (k:ℝ)⁻¹*(1+(k:ℝ)*((m:ℝ)^2)⁻¹) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk0.le)
    _ = (k:ℝ)⁻¹+((m:ℝ)^2)⁻¹ := by field_simp
    _ ≤ (k:ℝ)⁻¹+(k:ℝ)⁻¹ := add_le_add le_rfl hinv
    _ = _ := by ring

theorem hidden_revealing_probability_le {m : ℕ} (hm : 4 ≤ m)
    {esc κ : ℝ} (he : 0 < esc) (he1 : esc ≤ 1) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (q : Query m) :
    let w := width m esc windowConstant
    hiddenLaw m κ w {h | q ∈ hiddenRevealingSet h esc} ≤
      min 1 (ENNReal.ofReal (2/(count m κ w : ℝ))) := by
  dsimp only
  let w := width m esc windowConstant
  let _ := isProbabilityMeasure_hiddenLaw (show 1 ≤ m by omega) κ w
  apply le_min prob_le_one
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (hidden_revealing_probability_real_le hm he he1 hκ hκ1 q)

end DiffusionLower.SquareRoot.Revised
