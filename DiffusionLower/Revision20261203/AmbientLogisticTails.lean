import DiffusionLower.Revision20261203.AmbientLogisticLaw
import DiffusionLower.Revision20261203.CompactGaussianTailEvents
import DiffusionLower.Revision20261203.AmbientParameters

/-! Terminal local event probabilities for the actual logistic plus
Gaussian noise at the prescribed long log-uniform tail radius. -/

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

namespace DiffusionLower.Revision20261203

theorem ambient_logistic_tails {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (ambientLogisticLaw s).real (Ici x) ≤ exp (-x/s) ∧
      (ambientLogisticLaw s).real (Iic (-x)) ≤ exp (-x/s) := by
  have hTop : Tendsto (ambientLogisticCdf s) atTop (𝓝 1) := by
    have hA : Tendsto (fun y : ℝ => y/s) atTop atTop := tendsto_id.atTop_div_const hs
    have hE : Tendsto (fun y : ℝ => exp (-y/s)) atTop (𝓝 0) := by
      simp_rw [neg_div]
      exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hA)
    unfold ambientLogisticCdf
    have h := (tendsto_const_nhds (x := (1:ℝ))).add hE
    simpa only [add_zero, inv_one] using h.inv₀ (by norm_num)
  have hBot : Tendsto (ambientLogisticCdf s) atBot (𝓝 0) := by
    have hA : Tendsto (fun y : ℝ => y/s) atBot atBot := tendsto_id.atBot_div_const hs
    have hE : Tendsto (fun y : ℝ => exp (-y/s)) atBot atTop := by
      simp_rw [neg_div]
      exact tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hA)
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hE)
  have hI := (ambient_logistic_normalized hs).1
  have he (S : Set ℝ) (hS : MeasurableSet S) :
      (ambientLogisticLaw s).real S = ∫ y in S, ambientLogistic s y := by
    rw [measureReal_def, ambientLogisticLaw, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hI.restrict (Eventually.of_forall
        (fun y => (ambient_logistic_pos hs y).le)), ENNReal.toReal_ofReal]
    exact integral_nonneg (fun y => (ambient_logistic_pos hs y).le)
  have hRight := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun (y : ℝ) (_ : y ∈ Ici x) => ambient_logistic_cdf_hasDerivAt hs y) hI.restrict hTop
  have hLeft := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun (y : ℝ) (_ : y ∈ Iic (-x)) => ambient_logistic_cdf_hasDerivAt hs y) hI.restrict hBot
  have hx : 0 < exp (-x/s) := exp_pos _
  constructor
  · rw [he _ measurableSet_Ici, integral_Ici_eq_integral_Ioi, hRight]
    unfold ambientLogisticCdf
    have hP : 0 < 1+exp (-x/s) := by positivity
    have H : 1-(1+exp (-x/s))⁻¹ = exp (-x/s)/(1+exp (-x/s)) := by
      field_simp [hP.ne']
      ring
    rw [H]
    exact (div_le_iff₀ hP).2 (by nlinarith [sq_nonneg (exp (-x/s))])
  · rw [he _ measurableSet_Iic, hLeft, sub_zero]
    unfold ambientLogisticCdf
    rw [neg_neg, show x/s = -(-x/s) by ring, exp_neg]
    have H : 0 < 1+(exp (-x/s))⁻¹ := by positivity
    rw [← one_div]
    apply (div_le_iff₀ H).2
    rw [mul_add, mul_one, mul_inv_cancel₀ hx.ne']
    linarith

end DiffusionLower.Revision20261203
