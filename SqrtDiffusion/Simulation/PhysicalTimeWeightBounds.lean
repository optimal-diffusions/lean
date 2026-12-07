import SqrtDiffusion.Simulation.PhysicalTimeNestedRecord

/-!
# Damped physical-time gradient and weight bounds

These scalar estimates formalize the physical-time variance bound in the frozen
source, SHA256 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
lines 2671–2677, and its consequence for the weight in lines 2650–2655.
They are analytic bounds on the existing reference variance and weight scale;
this module makes no SDE-identification, truncation, or accuracy claim.
-/

noncomputable section
namespace SqrtDiffusion.Simulation.PhysicalTime

/-- Exact positive-damping ratio in the source's gradient variance estimate. -/
lemma damping_sq_div_variance {eta alpha delta : ℝ} (heta : 0 < eta)
    (halpha : 0 < alpha) (hdelta : 0 < delta) :
    damping alpha delta ^ 2 / variance eta alpha delta =
      alpha / (eta * (Real.exp (2 * alpha * delta) - 1)) := by
  have hx : 0 < 2 * alpha * delta := by positivity
  have he : 0 < Real.exp (2 * alpha * delta) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hen : Real.exp (2 * alpha * delta) ≠ 0 := (Real.exp_pos _).ne'
  rw [damping_sq, variance, ite_eq_right halpha.ne']
  rw [show -2 * alpha * delta = -(2 * alpha * delta) by ring, Real.exp_neg]
  field_simp [heta.ne', halpha.ne', hen, he.ne']

/-- Uniform gradient variance bound, including the undamped case `alpha = 0`. -/
lemma damping_sq_div_variance_le {eta alpha delta : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) (hdelta : 0 < delta) :
    damping alpha delta ^ 2 / variance eta alpha delta ≤ 1 / (2 * eta * delta) := by
  by_cases ha : alpha = 0
  · simp [ha]
  have hap : 0 < alpha := lt_of_le_of_ne halpha (Ne.symm ha)
  rw [damping_sq_div_variance heta hap hdelta]
  have hx : 0 < 2 * alpha * delta := by positivity
  have he : 0 < Real.exp (2 * alpha * delta) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  apply (div_le_div_iff₀ (mul_pos heta he) (by positivity)).mpr
  have hb := Real.add_one_le_exp (2 * alpha * delta)
  nlinarith [mul_nonneg heta.le (show 0 ≤ Real.exp (2 * alpha * delta) - 1 -
    2 * alpha * delta by linarith)]

/-- The source weight scale is nonnegative, even outside source-valid times. -/
lemma weightScale_nonneg (eta alpha t u : ℝ) : 0 ≤ weightScale eta alpha t u := by
  unfold weightScale
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (damping_pos _ _).le) (Real.sqrt_nonneg _)

/-- Squared source weight bound; `0 ≤ t` and `u < t` suffice for this scalar estimate. -/
lemma weightScale_sq_le {eta alpha t u : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) (ht : 0 ≤ t) (hut : u < t) :
    weightScale eta alpha t u ^ 2 ≤ 2 * t / eta := by
  have hdelta : 0 < t-u := sub_pos.mpr hut
  have hV := variance_nonneg heta.le halpha hdelta.le
  have hprod : 0 ≤ t * (t-u) := mul_nonneg ht hdelta.le
  have hb := damping_sq_div_variance_le heta halpha hdelta
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4 * t * (t-u) by positivity)
  have heq : 4 * t * (t-u) * (1 / (2 * eta * (t-u))) = 2 * t / eta := by
    field_simp
    ring
  rw [heq] at hmul
  unfold weightScale
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hprod, Real.sq_sqrt hV]
  convert hmul using 1
  ring

/-- Unsquared source weight bound. -/
lemma weightScale_le_sqrt {eta alpha t u : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) (ht : 0 ≤ t) (hut : u < t) :
    weightScale eta alpha t u ≤ Real.sqrt (2 * t / eta) :=
  Real.le_sqrt_of_sq_le (weightScale_sq_le heta halpha ht hut)

/-- Combined nonnegative, uniformly bounded source weight scale. -/
lemma weightScale_bounds {eta alpha t u : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) (ht : 0 ≤ t) (hut : u < t) :
    0 ≤ weightScale eta alpha t u ∧
      weightScale eta alpha t u ≤ Real.sqrt (2 * t / eta) :=
  ⟨weightScale_nonneg _ _ _ _, weightScale_le_sqrt heta halpha ht hut⟩

end SqrtDiffusion.Simulation.PhysicalTime
