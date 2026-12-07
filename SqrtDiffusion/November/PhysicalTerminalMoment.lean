import SqrtDiffusion.November.OccupationWeight
import SqrtDiffusion.November.TerminalMoment
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Real

namespace SqrtDiffusion.November

/-- The measurable random occupation at a fixed time, in elapsed coordinates. -/
theorem measurable_covariance_occupation {Ω : Type*} [MeasurableSpace Ω] (F : ℝ → Ω → ℝ)
    (hF : Measurable (Function.uncurry F)) (t : ℝ) :
    Measurable (fun ω ↦ ∫ u in 0..t, F u ω) := by
  exact (hF.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc 0 t))).measurable.sub
    (hF.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc t 0))).measurable

/-- A physically defined terminal moment, conditional only on integrability
of the energy and the appendix's weighted covariance bound at each prefix.
The theorem supplies the pathwise clipping calculation, the product-law
integration, continuity, Grönwall, and the scheduled-rate arithmetic. -/
theorem terminal_clipped_moment_of_weighted_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : ℝ → Ω → ℝ)
    (hF : Measurable (Function.uncurry F)) (hpath : ∀ ω, Continuous (fun u ↦ F u ω))
    (T q D c C : ℝ) (hT : 0 < T) (hq : 2 ≤ q) (hD : 0 < D) (hc : 0 < c)
    (hC : 1 ≤ C) (hsmall : 2*(1+C)*(c+c^2) ≤ 1) (hpos : ∀ u ∈ Icc 0 T, ∀ ω, 0 ≤ F u ω) :
    let rate := c*q/(sqrt (T*(q+T)*D)+q^2)
    let w := fun u ω ↦ occupationWeight (fun v ↦ F v ω) rate q u
    let G := fun u ↦ ∫ ω, w u ω ∂P
    let energy := fun t ω ↦ ∫ u in 0..t, w u ω * (F u ω)^2
    (∀ t ∈ Icc 0 T, Integrable (energy t) P) →
    (∀ t ∈ Icc 0 T, ∫ ω, energy t ω ∂P ≤ C*D*(G t+(1+rate^2*D)*(∫ u in 0..t, G u))) →
    G T ≤ 2*exp (q/2) := by
  intro rate w G energy hi henergy
  have hqpos : 0 < q := by linarith
  have hr : 0 < rate := by dsimp [rate]; positivity
  have cw ω : Continuous (fun u ↦ w u ω) := continuous_occupationWeight _ (hpath ω) _ _
  have wm t : Measurable (w t) := ((measurable_const.mul
    (measurable_covariance_occupation F hF t)).min measurable_const).exp
  have wm2 : Measurable (Function.uncurry w) := measurable_uncurry_of_continuous_of_measurable cw wm
  have pos t ω : 0 ≤ w t ω := (exp_pos _).le
  have bd t ω : ‖w t ω‖ ≤ exp (2*q) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pos t ω)]
    exact exp_le_exp.mpr (min_le_right _ _)
  have wInt t : Integrable (w t) P := (integrable_const (exp (2*q))).mono'
    (wm t).aestronglyMeasurable (ae_of_all _ (bd t))
  have cG : Continuous G := continuous_of_dominated (fun t ↦ (wm t).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ (bd t)) (integrable_const (exp (2*q))) (ae_of_all _ cw)
  have gpos t : 0 ≤ G t := integral_nonneg (pos t)
  have est t (ht : t ∈ Icc 0 T) (b : ℝ) (hb : 0 < b) :
      G t - 1 ≤ b*(∫ ω, energy t ω ∂P) + rate^2/(4*b)*(∫ u in 0..t, G u) := by
    let d := rate^2/(4*b)
    have Y (v : ℝ) : rate*v ≤ b*v^2+d := by
      have H := sq_nonneg (2*b*v-rate)
      have H' : d*(4*b) = rate^2 := by dsimp [d]; field_simp
      apply le_of_mul_le_mul_right (a := 4*b) _ (by positivity)
      nlinarith
    have rpath ω : w t ω-1 ≤ b*energy t ω + d*(∫ u in 0..t, w u ω) := by
      have h := occupationWeight_increment (fun u ↦ F u ω) (hpath ω) t rate q ht.1 hr.le hqpos.le
        (fun u hu ↦ hpos u ⟨hu.1,hu.2.trans ht.2⟩ ω)
      have ec : Continuous (fun u ↦ w u ω*(F u ω)^2) := (cw ω).mul ((hpath ω).pow 2)
      have cmp := intervalIntegral.integral_mono_on (μ := volume) ht.1
        ((cw ω).mul (continuous_const.mul (hpath ω)) |>.intervalIntegrable 0 t)
        (((continuous_const.mul ec).add (continuous_const.mul (cw ω))).intervalIntegrable 0 t)
        (fun u _ ↦ (mul_le_mul_of_nonneg_left (Y (F u ω)) (pos u ω)).trans_eq
          (by ring : w u ω * (b*(F u ω)^2+d) = b*(w u ω*(F u ω)^2)+d*w u ω))
      simp only [Pi.add_apply,Pi.mul_apply] at cmp
      rw [intervalIntegral.integral_add (f := fun u ↦ b*(w u ω*(F u ω)^2)) (g := fun u ↦ d*w u ω)
        ((continuous_const.mul ec).intervalIntegrable 0 t) ((continuous_const.mul (cw ω)).intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at cmp
      exact h.trans cmp
    let m := volume.restrict (uIoc 0 t)
    let : IsFiniteMeasure m := Real.isFiniteMeasure_restrict_Ioc _ _
    have prodInt : Integrable (Function.uncurry w) (m.prod P) :=
      (integrable_const (exp (2*q))).mono' wm2.aestronglyMeasurable (ae_of_all _ (fun p ↦ bd p.1 p.2))
    have pathInt : Integrable (fun ω ↦ ∫ u in 0..t, w u ω) P := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      simpa [m,uIoc_of_le ht.1] using prodInt.integral_prod_right
    have both := integral_mono ((wInt t).sub (integrable_const (1:ℝ)))
      (((hi t ht).const_mul b).add (pathInt.const_mul d)) rpath
    simp only [Pi.sub_apply,Pi.add_apply] at both
    rw [integral_sub (wInt t) (integrable_const _),integral_add ((hi t ht).const_mul b) (pathInt.const_mul d),
      integral_const_mul,integral_const_mul,← intervalIntegral_integral_swap prodInt] at both
    simpa [G,d] using both
  let k := (1+C)*(rate*sqrt D+rate^2*D)
  have growth := clipped_moment_gronwall G cG hT.le (k := k) (by dsimp [k]; positivity)
    (fun t _ ↦ gpos t) (fun t ht ↦ absorb_weighted_covariance (gpos t)
      (intervalIntegral.integral_nonneg ht.1 (fun u _ ↦ gpos u)) hr hD hC (est t ht) (henergy t ht))
  exact growth.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (occupation_rate_margin hT hqpos hD hc hC hsmall)) (by norm_num))

end SqrtDiffusion.November
