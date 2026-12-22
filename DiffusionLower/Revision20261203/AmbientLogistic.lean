import DiffusionLower.Revision20261203.LogUniformEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The actual logistic kernel of Theorem 4.4, in its equivalent
exponential form. This records positivity, normalization and the two
logarithmic derivative controls needed downstream. -/

open MeasureTheory Real Filter Set
open scoped Topology

namespace DiffusionLower.Revision20261203

noncomputable def ambientLogistic (s x : ℝ) : ℝ :=
  exp (-x/s)/(s*(1+exp (-x/s))^2)

noncomputable def ambientLogisticCdf (s x : ℝ) : ℝ :=
  (1+exp (-x/s))⁻¹

noncomputable def ambientLogisticScore (s x : ℝ) : ℝ :=
  (exp (-x/s)-1)/(s*(1+exp (-x/s)))

theorem ambient_logistic_pos {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < ambientLogistic s x := by unfold ambientLogistic; positivity

private theorem ambient_exp_hasDerivAt (s x : ℝ) :
    HasDerivAt (fun y => exp (-y/s)) (-(exp (-x/s))/s) x := by
  apply (((hasDerivAt_id x).neg.div_const s).exp).congr_deriv
  change exp (-x/s)*(-1/s) = _
  ring

theorem ambient_logistic_cdf_hasDerivAt {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (ambientLogisticCdf s) (ambientLogistic s x) x := by
  let a := exp (-x/s)
  have ha : 0 < 1+a := by unfold a; positivity
  apply (((ambient_exp_hasDerivAt s x).const_add 1).inv ha.ne').congr_deriv
  change -(-a/s)/(1+a)^2 = a/(s*(1+a)^2)
  field_simp

theorem ambient_logistic_derivative {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (ambientLogistic s)
      (ambientLogistic s x * ambientLogisticScore s x) x := by
  let a := exp (-x/s)
  have ha : 0 < 1+a := by unfold a; positivity
  have hd := ambient_exp_hasDerivAt s x
  have HD := ((hd.const_add 1).pow 2).const_mul s
  have hNZ : s*(1+a)^2 ≠ 0 := (by positivity : 0 < s*(1+a)^2).ne'
  apply (hd.div HD hNZ).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, show 2-1=(1:ℕ) by decide, pow_one]
  change ((-a/s)*(s*(1+a)^2)-a*(s*(2*(1+a)*(-a/s))))/(s*(1+a)^2)^2 =
    a/(s*(1+a)^2)*((a-1)/(s*(1+a)))
  field_simp
  ring

theorem ambient_logistic_log_derivative {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun y => log (ambientLogistic s y)) (ambientLogisticScore s x) x := by
  have hn := (ambient_logistic_pos hs x).ne'
  exact ((ambient_logistic_derivative hs x).log hn).congr_deriv
    (by field_simp)

theorem ambient_logistic_score_derivative {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (ambientLogisticScore s) (-2*exp (-x/s)/(s^2*(1+exp (-x/s))^2)) x := by
  let a := exp (-x/s)
  have ha : 0 < 1+a := by unfold a; positivity
  have hd := ambient_exp_hasDerivAt s x
  have hNZ : s*(1+a) ≠ 0 := (by positivity : 0 < s*(1+a)).ne'
  apply ((hd.sub_const 1).div ((hd.const_add 1).const_mul s) hNZ).congr_deriv
  change ((-a/s)*(s*(1+a))-(a-1)*(s*(-a/s)))/(s*(1+a))^2 =
    -2*a/(s^2*(1+a)^2)
  field_simp
  ring

theorem ambient_logistic_score_bounds {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |ambientLogisticScore s x| ≤ 1/s ∧
    -(1/(2*s^2)) ≤ -2*exp (-x/s)/(s^2*(1+exp (-x/s))^2) ∧
    -2*exp (-x/s)/(s^2*(1+exp (-x/s))^2) ≤ 0 := by
  let a := exp (-x/s)
  have ha : 0 < a := exp_pos _
  have hp : 0 < 1+a := by positivity
  have hs2 : 0 < s^2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold ambientLogisticScore
    change |((a-1)/(s*(1+a)))| ≤ 1/s
    rw [abs_div, abs_of_pos (mul_pos hs hp)]
    apply (div_le_iff₀ (mul_pos hs hp)).2
    rw [show 1/s*(s*(1+a)) = 1+a by field_simp]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · change -(1/(2*s^2)) ≤ -2*a/(s^2*(1+a)^2)
    have h4 : 4*a ≤ (1+a)^2 := by nlinarith [sq_nonneg (a-1)]
    have h1 : 2*a/(1+a)^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have h2 := div_le_div_of_nonneg_right h1 hs2.le
    convert neg_le_neg h2 using 1 <;> field_simp
  · change -2*a/(s^2*(1+a)^2) ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem ambient_logistic_normalized {s : ℝ} (hs : 0 < s) :
    Integrable (ambientLogistic s) ∧ (∫ x, ambientLogistic s x) = 1 := by
  have hC (x : ℝ) : 0 ≤ ambientLogisticCdf s x ∧ ambientLogisticCdf s x ≤ 1 := by
    unfold ambientLogisticCdf
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [exp_pos (-x/s)])⟩
  obtain ⟨hi,_⟩ := integrable_derivative_of_bounded_posterior
    (ambient_logistic_cdf_hasDerivAt hs) (fun x => (hC x).1) (fun x => (hC x).2)
    (fun x => (ambient_logistic_pos hs x).le)
  refine ⟨hi, ?_⟩
  have hA : Tendsto (fun x : ℝ => x/s) atTop atTop := by
    exact (tendsto_id.atTop_div_const hs)
  have hB : Tendsto (fun x : ℝ => x/s) atBot atBot := by
    exact (tendsto_id.atBot_div_const hs)
  have hE0 : Tendsto (fun x : ℝ => exp (-x/s)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hA)
  have hEinf : Tendsto (fun x : ℝ => exp (-x/s)) atBot atTop := by
    simp_rw [neg_div]
    exact tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hB)
  have htB : Tendsto (ambientLogisticCdf s) atBot (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_add_const_left _ 1 hEinf
  have htA : Tendsto (ambientLogisticCdf s) atTop (𝓝 1) := by
    have H : Tendsto (fun x : ℝ => 1+exp (-x/s)) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add hE0
    unfold ambientLogisticCdf
    simpa only [add_zero, inv_one] using H.inv₀ (by norm_num)
  rw [integral_of_hasDerivAt_of_tendsto (ambient_logistic_cdf_hasDerivAt hs) hi htB htA,
    sub_zero]

end DiffusionLower.Revision20261203
