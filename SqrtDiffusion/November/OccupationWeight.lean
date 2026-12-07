import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Real

namespace SqrtDiffusion.November

/-- The appendix's clipped exponential along the actual covariance integral
on [0,t]. A time translation identifies any deterministic interval. -/
noncomputable def occupationWeight (f : ℝ → ℝ) (rate q t : ℝ) : ℝ :=
  exp (min (rate*(∫ u in 0..t, f u)) (2*q))

theorem continuous_occupationWeight (f : ℝ → ℝ) (hf : Continuous f) (rate q : ℝ) :
    Continuous (occupationWeight f rate q) := by
  have h := (intervalIntegral.differentiable_integral_of_continuous (a := (0:ℝ)) hf).continuous
  exact ((continuous_const.mul h).min continuous_const).rexp

/-- Integrate the ordinary exponential up to the attained clipped level.
At the clipping kink and on a flat segment no derivative of min is assumed. -/
theorem occupationWeight_increment (f : ℝ → ℝ) (hf : Continuous f)
    (t rate q : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ rate) (hq : 0 ≤ q)
    (hpos : ∀ u ∈ Icc 0 t, 0 ≤ f u) :
    occupationWeight f rate q t - 1 ≤ ∫ u in 0..t, occupationWeight f rate q u * (rate*f u) := by
  let A := fun v : ℝ ↦ rate*(∫ u in 0..v, f u)
  have dA v : HasDerivAt A (rate*f v) v :=
    (intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := v)
      (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_mul rate
  have cont : Continuous A := continuous_iff_continuousAt.mpr fun v ↦ (dA v).continuousAt
  have Az : A 0 = 0 := by simp [A]
  have pos : ∀ᵐ u ∂volume.restrict (Ioc 0 t), 0 ≤ f u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hpos u ⟨hu.1.le,hu.2⟩
  have monoA {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ t) : A u ≤ A v := by
    have hp : ∀ᵐ w ∂volume.restrict (Ioc 0 v), 0 ≤ f w :=
      (ae_restrict_mem measurableSet_Ioc).mono fun w hw ↦ hpos w ⟨hw.1.le,hw.2.trans hv⟩
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hu huv hp (hf.intervalIntegrable 0 v)) hr
  let y := min (A t) (2*q)
  have hy : y ∈ Icc (A 0) (A t) :=
    ⟨le_min (monoA (u := 0) le_rfl ht le_rfl) (by rw [Az]; positivity),min_le_left _ _⟩
  obtain ⟨r,hrange,hrval⟩ := intermediate_value_Icc ht cont.continuousOn hy
  let W := occupationWeight f rate q
  have cW := continuous_occupationWeight f hf rate q
  have cl : Continuous (fun u ↦ W u * (rate*f u)) := cW.mul (continuous_const.mul hf)
  have orig : Continuous (fun u ↦ exp (A u)*(rate*f u)) := cont.rexp.mul (continuous_const.mul hf)
  have intEq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := r)
    (fun x _ ↦ (dA x).exp) (orig.intervalIntegrable 0 r)
  have heq : ∫ u in 0..r, W u * (rate*f u) = ∫ u in 0..r, exp (A u)*(rate*f u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hrange.1] at hu
    have hlevel : A u ≤ 2*q := (monoA hu.1 hu.2 hrange.2).trans (hrval.le.trans (min_le_right _ _))
    change exp (min (A u) _) * _ = _
    rw [min_eq_left hlevel]
  change exp y - 1 ≤ _
  have changeLevel : exp y - 1 = ∫ u in 0..r, W u * (rate*f u) := by
    rw [heq,intEq,hrval,Az,Real.exp_zero]
  rw [changeLevel]
  exact intervalIntegral.integral_mono_interval le_rfl hrange.1 hrange.2
    (pos.mono fun u hu ↦ mul_nonneg (exp_pos _).le (mul_nonneg hr hu)) (cl.intervalIntegrable 0 t)

end SqrtDiffusion.November
