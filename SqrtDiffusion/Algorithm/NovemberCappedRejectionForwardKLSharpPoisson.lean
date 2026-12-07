import SqrtDiffusion.Algorithm.NovemberFORSSourcePoissonCut

/-! A cap-independent envelope for the counts paid before the first zero
on an independent Poisson(2) tape. An explicit positive exponential tilt
makes the conditional continuation coefficient exactly 1 - exp(-2)/2. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace SqrtDiffusion.Simulation.CCDR

/-- Sum the positive counts up to (but not through) the first zero. -/
def poissonPaidEnvelope : (R : ℕ) → AttemptArray ℕ R → ℕ
  | 0, _ => 0
  | R+1, w => if w.1 = 0 then 0 else w.1 + poissonPaidEnvelope R w.2

theorem measurable_poissonPaidEnvelope (R : ℕ) : Measurable (poissonPaidEnvelope R) := by
  induction R with
  | zero => exact measurable_const
  | succ R ih =>
    exact Measurable.ite (measurable_fst (measurableSet_singleton (0:ℕ)))
      measurable_const (measurable_fst.add (ih.comp measurable_snd))

/-- Choose the tilt so that the full Poisson mgf equals 1 + exp(-2)/2. -/
def poissonPaidRate : ℝ := Real.log (1 + Real.log (1 + Real.exp (-2) / 2) / 2)

theorem poissonPaidRate_pos : 0 < poissonPaidRate := by
  apply Real.log_pos
  have h : 0 < Real.log (1 + Real.exp (-2) / 2) := Real.log_pos (by linarith [Real.exp_pos (-2)])
  linarith

private theorem poissonPaid_exp_mass :
    HasSum (fun j : ℕ => countMass 2 j * Real.exp (poissonPaidRate * (j:ℝ)))
      (1 + Real.exp (-2) / 2) := by
  let m : ℝ≥0 := ⟨Real.exp poissonPaidRate, (Real.exp_pos _).le⟩
  have h := uncut_sum m
  have h0 : 0 < Real.log (1 + Real.exp (-2) / 2) := Real.log_pos (by linarith [Real.exp_pos (-2)])
  have he : Real.exp poissonPaidRate = 1 + Real.log (1 + Real.exp (-2) / 2) / 2 :=
    Real.exp_log (by linarith only [h0])
  have hval : acceptWeight (m:ℝ) = 1 + Real.exp (-2) / 2 := by
    change Real.exp (-2 + 2 * Real.exp poissonPaidRate) = _
    rw [he,show -2 + 2*(1 + Real.log (1 + Real.exp (-2) / 2) / 2) =
      Real.log (1 + Real.exp (-2) / 2) by ring,Real.exp_log (by positivity)]
  rw [hval] at h
  change HasSum (fun j : ℕ => countMass 2 j * (Real.exp poissonPaidRate)^j) _ at h
  simpa only [mul_comm poissonPaidRate,Real.exp_nat_mul] using h

private theorem poissonPaid_one_step :
    (∫⁻ j : ℕ, (if j = 0 then 1 else ENNReal.ofReal (Real.exp (poissonPaidRate * (j:ℝ))) * 2)
      ∂poissonMeasure 2) = 2 := by
  let a := fun j : ℕ => countMass 2 j * Real.exp (poissonPaidRate * (j:ℝ))
  have ha : HasSum a (1 + Real.exp (-2) / 2) := poissonPaid_exp_mass
  have h0 : a 0 = Real.exp (-2) := by
    simp [a,countMass,poissonMeasure_real_singleton]
  have hpos (j : ℕ) : 0 ≤ a j := mul_nonneg (countMass_nonneg _ _) (Real.exp_pos _).le
  have htail : Summable (fun i => a (i+1)) := (summable_nat_add_iff 1).2 ha.summable
  have split := ha.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,h0,ha.tsum_eq] at split
  have htotal : Real.exp (-2) + (∑' i : ℕ, a (i+1)) * 2 = 2 := by linarith only [split]
  have hsingle (j : ℕ) : poissonMeasure 2 {j} = ENNReal.ofReal (countMass 2 j) :=
    (ofReal_measureReal (measure_ne_top _ _)).symm
  rw [lintegral_countable',tsum_eq_zero_add' ENNReal.summable]
  simp only [ite_true,Nat.add_one_ne_zero,ite_false,one_mul,hsingle]
  have hzero : countMass 2 0 = Real.exp (-2) := by simp [countMass,poissonMeasure_real_singleton]
  rw [hzero]
  have hterm (i : ℕ) :
      ENNReal.ofReal (Real.exp (poissonPaidRate * (↑(i+1):ℝ))) * 2 *
        ENNReal.ofReal (countMass 2 (i+1)) = ENNReal.ofReal (a (i+1)) * 2 := by
    dsimp only [a]
    rw [ENNReal.ofReal_mul (countMass_nonneg _ _)]
    ac_rfl
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ←ENNReal.ofReal_tsum_of_nonneg (fun i => hpos (i+1)) htail]
  have ht0 : 0 ≤ ∑' i : ℕ, a (i+1) := tsum_nonneg fun i => hpos (i+1)
  simpa only [ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg ht0 (by norm_num : (0:ℝ) ≤ 2)),
    ENNReal.ofReal_mul' (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using
    congrArg ENNReal.ofReal htotal

private theorem measurable_poissonPaidWeight (R : ℕ) : Measurable (fun w =>
    ENNReal.ofReal (Real.exp (poissonPaidRate * (poissonPaidEnvelope R w : ℝ)))) := by
  have h := measurable_poissonPaidEnvelope R
  fun_prop

theorem poissonPaidEnvelope_exp_bound (R : ℕ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (poissonPaidRate * (poissonPaidEnvelope R w : ℝ)))
      ∂attemptArrayLaw (poissonMeasure 2) R) ≤ 2 := by
  induction R with
  | zero => norm_num [poissonPaidEnvelope,attemptArrayLaw]
  | succ R ih =>
    rw [attemptArrayLaw,lintegral_prod _ (measurable_poissonPaidWeight (R+1)).aemeasurable]
    refine le_trans (lintegral_mono (g := fun j : ℕ => if j = 0 then 1 else
      ENNReal.ofReal (Real.exp (poissonPaidRate * (j:ℝ))) * 2) ?_) poissonPaid_one_step.le
    intro j
    by_cases hj : j = 0
    · subst j; simp [poissonPaidEnvelope]
    · simp only [poissonPaidEnvelope,hj,ite_false,Nat.cast_add,mul_add,Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_const_mul _ (measurable_poissonPaidWeight R)]
      exact mul_le_mul_right ih _

theorem poissonPaidEnvelope_mean_bound (R : ℕ) :
    (∫⁻ w, (poissonPaidEnvelope R w : ℝ≥0∞) ∂attemptArrayLaw (poissonMeasure 2) R) ≤
      ENNReal.ofReal (2 / poissonPaidRate) := by
  have hpoint (n : ℕ) : (n : ℝ≥0∞) ≤ ENNReal.ofReal (1 / poissonPaidRate) *
      ENNReal.ofReal (Real.exp (poissonPaidRate * (n:ℝ))) := by
    rw [←ENNReal.ofReal_mul' (Real.exp_pos _).le, ←ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [one_div,inv_mul_eq_div,le_div_iff₀ poissonPaidRate_pos,mul_comm]
    linarith only [Real.add_one_le_exp (poissonPaidRate * (n:ℝ))]
  calc
    _ ≤ _ := lintegral_mono (fun w => hpoint (poissonPaidEnvelope R w))
    _ = _ := lintegral_const_mul _ (measurable_poissonPaidWeight R)
    _ ≤ ENNReal.ofReal (1 / poissonPaidRate) * 2 := mul_le_mul_right (poissonPaidEnvelope_exp_bound R) _
    _ = ENNReal.ofReal (2 / poissonPaidRate) := by
      rw [show 2 / poissonPaidRate = (1 / poissonPaidRate) * 2 by ring,
        ENNReal.ofReal_mul' (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]

end SqrtDiffusion.Simulation.CCDR
