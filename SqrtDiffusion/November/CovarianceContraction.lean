import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace SqrtDiffusion.November

/-- Pathwise dissipative estimate for the frozen reverse-flow covector.
Here A(t) is the action C_t w_t. Only its quadratic form on w and the
posterior-gradient bound are needed. This also covers zero diffusion. -/
theorem reverse_covector_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w g A : ℝ → E) (Γ : ℝ → ℝ) (η t : ℝ) (ht : 0 ≤ t) (hη : 0 ≤ η) (hhalf : η ≤ 1/2)
    (hw : Continuous w) (hg : Continuous g) (hA : Continuous A) (hΓ : Continuous Γ)
    (hw0 : w 0 = 0)
    (hd : ∀ u ∈ Icc 0 t, HasDerivAt w (g u - η • w u - (1-η) • A u) u)
    (hpsd : ∀ u ∈ Icc 0 t, 0 ≤ ⟪w u, A u⟫_ℝ)
    (hΓpos : ∀ u ∈ Icc 0 t, 0 ≤ Γ u)
    (hgrad : ∀ u ∈ Icc 0 t, ⟪w u, g u⟫_ℝ^2 ≤ ⟪w u, A u⟫_ℝ * Γ u) :
    ∫ u in 0..t, ⟪w u, A u⟫_ℝ ≤ 4*∫ u in 0..t, Γ u := by
  let Q := fun u ↦ ⟪w u,A u⟫_ℝ
  let de := fun u ↦ 2*⟪w u,g u-η • w u-(1-η) • A u⟫_ℝ
  have cq : Continuous Q := hw.inner hA
  have ce : Continuous de := continuous_const.mul (hw.inner
    ((hg.sub (continuous_const.smul hw)).sub (continuous_const.smul hA)))
  have H u (hu : u ∈ Icc 0 t) : Q u ≤ 4*Γ u-2*de u := by
    have hq := hpsd u hu
    have hgp := hΓpos u hu
    have root : ⟪w u,g u⟫_ℝ ≤ Q u/4 + Γ u := by
      have upper : ⟪w u,g u⟫_ℝ^2 ≤ (Q u/4+Γ u)^2 :=
        (hgrad u hu).trans (by dsimp [Q]; nlinarith [sq_nonneg (⟪w u,A u⟫_ℝ/4-Γ u)])
      have positive : 0 ≤ Q u/4+Γ u := by dsimp [Q]; positivity
      nlinarith [sq_nonneg (⟪w u,g u⟫_ℝ-(Q u/4+Γ u))]
    dsimp [de,Q] at *
    simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg hη (sq_nonneg ‖w u‖),mul_le_mul_of_nonneg_right hhalf hq]
  have cmp := intervalIntegral.integral_mono_on (μ := volume) ht (cq.intervalIntegrable 0 t)
    (((continuous_const.mul hΓ).sub (continuous_const.mul ce)).intervalIntegrable 0 t) H
  simp only [Pi.sub_apply,Pi.mul_apply] at cmp
  rw [intervalIntegral.integral_sub (f := fun u ↦ 4*Γ u) (g := fun u ↦ 2*de u)
    ((continuous_const.mul hΓ).intervalIntegrable 0 t) ((continuous_const.mul ce).intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at cmp
  have endpt : ∫ u in 0..t, de u = ‖w t‖^2 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
      (f := fun u ↦ ‖w u‖^2) (f' := de)
      (fun u hu ↦ (hd u (by simpa [uIcc_of_le ht] using hu)).norm_sq) (ce.intervalIntegrable 0 t)
    simpa [hw0] using he
  rw [endpt] at cmp
  change (∫ u in 0..t, Q u) ≤ _
  linarith [sq_nonneg ‖w t‖]

end SqrtDiffusion.November
