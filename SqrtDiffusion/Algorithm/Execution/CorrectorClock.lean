import SqrtDiffusion.Algorithm.Execution.ExactCoarsePrecorrectorExecution

/-! # The direct corrector's deterministic clock

No stochastic time-change or output-law assertion is made here. The inverse is
used only at nonnegative transformed times; the total real logarithm otherwise
has values outside its source domain.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Set

def correctorClock (eta tau : ℝ) : ℝ := (Real.exp (2 * eta * tau) - 1) / (2 * eta)
def correctorInverseClock (eta sigma : ℝ) : ℝ := Real.log (1 + 2 * eta * sigma) / (2 * eta)

@[simp] theorem correctorClock_zero (eta : ℝ) : correctorClock eta 0 = 0 := by
  simp [correctorClock]
@[simp] theorem correctorInverseClock_zero (eta : ℝ) : correctorInverseClock eta 0 = 0 := by
  simp [correctorInverseClock]

theorem continuous_correctorClock (eta : ℝ) : Continuous (correctorClock eta) := by
  unfold correctorClock
  fun_prop

theorem measurable_correctorInverseClock (eta : ℝ) : Measurable (correctorInverseClock eta) := by
  unfold correctorInverseClock
  fun_prop

variable {eta : ℝ} (heta : 0 < eta)
include heta

theorem correctorClock_strictMono : StrictMono (correctorClock eta) := by
  intro x y hxy
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * eta)).2
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (by positivity))) 1)

theorem correctorInverseClock_strictMonoOn : StrictMonoOn (correctorInverseClock eta) (Ici 0) := by
  intro x hx y hy hxy
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * eta)).2
  apply Real.log_lt_log (by nlinarith [mul_nonneg heta.le hx])
  nlinarith [mul_lt_mul_of_pos_left hxy (show 0 < 2 * eta by positivity)]

theorem correctorInverseClock_clock (tau : ℝ) :
    correctorInverseClock eta (correctorClock eta tau) = tau := by
  have hn : 2 * eta ≠ 0 := by positivity
  have he : 1 + 2 * eta * correctorClock eta tau = Real.exp (2 * eta * tau) := by
    unfold correctorClock
    field_simp
    ring
  rw [correctorInverseClock, he, Real.log_exp]
  field_simp

theorem correctorClock_inverseClock {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    correctorClock eta (correctorInverseClock eta sigma) = sigma := by
  have hn : 2 * eta ≠ 0 := by positivity
  have hp : 0 < 1 + 2 * eta * sigma := by positivity
  unfold correctorClock correctorInverseClock
  rw [mul_div_cancel₀ _ hn, Real.exp_log hp]
  field_simp
  ring

theorem correctorClock_nonneg {tau : ℝ} (htau : 0 ≤ tau) : 0 ≤ correctorClock eta tau := by
  simpa only [correctorClock_zero] using (correctorClock_strictMono heta).monotone htau

theorem correctorClock_pos {tau : ℝ} (htau : 0 < tau) : 0 < correctorClock eta tau := by
  simpa only [correctorClock_zero] using correctorClock_strictMono heta htau

theorem correctorInverseClock_nonneg {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    0 ≤ correctorInverseClock eta sigma := by
  exact div_nonneg (Real.log_nonneg (by nlinarith [mul_nonneg heta.le hsigma])) (by positivity)

/-- The nonnegative-domain premise is essential for the total real logarithm. -/
theorem correctorInverseClock_mem_iff {h sigma : ℝ} (hsigma : 0 ≤ sigma) :
    sigma ∈ Icc 0 (correctorClock eta h) ↔ correctorInverseClock eta sigma ∈ Icc 0 h := by
  constructor
  · intro hs
    refine ⟨correctorInverseClock_nonneg heta hsigma, ?_⟩
    apply (correctorClock_strictMono heta).le_iff_le.mp
    rw [correctorClock_inverseClock heta hsigma]
    exact hs.2
  · intro ht
    refine ⟨hsigma, ?_⟩
    simpa only [correctorClock_inverseClock heta hsigma] using
      (correctorClock_strictMono heta).monotone ht.2

/-- Elementary finite-horizon bound; no Brownian law is invoked. -/
theorem correctorClock_le_two_mul {h : ℝ} (hh : 0 ≤ h) (hsmall : 2 * eta * h ≤ Real.log 2) :
    correctorClock eta h ≤ 2 * h := by
  have ha : 0 ≤ 2 * eta * h := by positivity
  have hl : Real.log 2 ≤ 1 := by
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hl ⊢
    exact hl
  have hb := Real.abs_exp_sub_one_le (x := 2 * eta * h)
    (by rw [abs_of_nonneg ha]; exact hsmall.trans hl)
  have he : 0 ≤ Real.exp (2 * eta * h) - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha)
  rw [abs_of_nonneg he, abs_of_nonneg ha] at hb
  apply (div_le_iff₀ (by positivity : 0 < 2 * eta)).2
  nlinarith

end SqrtDiffusion.Algorithm.Execution
