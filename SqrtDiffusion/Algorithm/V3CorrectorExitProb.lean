import SqrtDiffusion.Algorithm.V3CorrectorTwoRadius
import Mathlib.Analysis.ODE.Gronwall

/-!
# Uniform control of the clipped corrector diffusions under linear growth

For the exact score the normalized unclipped drift `D_unc(σ, y) = e^{-ητ} V(σ, y)` has linear growth,
`‖V(σ, y)‖ ≤ A (1 + ‖y‖)`, uniformly in the label (`hlin`, a consequence of the linear growth of the
posterior mean, `Diffusion.posteriorMean_linear_growth`, and the boundedness of the stored predictor).  Then
for every clipping radius `r`, under the exact clipped tilt `Q*_r` the baseline coordinate `Y` satisfies the
integral equation `Y_t = √(2η) (W_t - W_0) + ∫_0^t D*_r` with a Brownian motion `W` (`noisePath`) and
`‖D*_r‖ ≤ ‖V‖ ≤ A(1 + ‖Y‖)`, so Grönwall's inequality gives `sup‖Y‖ ≤ e^{A clock(h)}(2√(2η) sup‖W‖ + A clock(h))`
independently of `r`.  This is the only use of the clipping radius to be removed in the limit `r → ∞`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set

/-- Radial clipping does not increase the norm. -/
theorem norm_correctorClip_le_self {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R)
    (v : EuclideanSpace ℝ ι) : ‖correctorClip R v‖ ≤ ‖v‖ := by
  by_cases hv : ‖v‖ ≤ R
  · rw [correctorClip_of_norm_le hv]
  · rw [not_le] at hv
    exact (norm_correctorClip_le hR v).trans hv.le

/-- **Integral Grönwall inequality** for a continuous function `y` with
`‖y t‖ ≤ a + A ∫_0^t ‖y‖` on `[0,T]`: then `‖y t‖ ≤ a e^{A T}` there. -/
theorem norm_le_mul_exp_of_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (y : ℝ → E) (hy : Continuous y)
    (hineq : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ a + A * ∫ u in (0 : ℝ)..t, ‖y u‖) :
    ∀ t ∈ Icc 0 T, ‖y t‖ ≤ a * Real.exp (A * T) := by
  intro t ht
  let Φ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, ‖y u‖
  have hcont : Continuous (fun u => ‖y u‖) := hy.norm
  have hderiv : ∀ x ∈ Ico (0 : ℝ) T, HasDerivWithinAt Φ ‖y x‖ (Ici x) x := fun x _ =>
    ((intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt)).hasDerivWithinAt
  have hΦc : ContinuousOn Φ (Icc 0 T) :=
    (intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0).continuousOn
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := Φ) (f' := fun x => ‖y x‖) (δ := 0)
    (K := A) (ε := a) (a := 0) (b := T) hΦc hderiv (by simp [Φ])
    (fun x hx => by
      have := hineq x ⟨hx.1, hx.2.le⟩
      have hΦn : 0 ≤ Φ x := intervalIntegral.integral_nonneg hx.1 (fun _ _ => norm_nonneg _)
      rw [norm_norm, Real.norm_of_nonneg hΦn]
      change ‖y x‖ ≤ A * (∫ u in (0 : ℝ)..x, ‖y u‖) + a
      linarith) t ht
  rw [sub_zero] at hb
  have hΦt : Φ t ≤ a / A * (Real.exp (A * t) - 1) := by
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _))] at hb
    have hne : A ≠ 0 := hA.ne'
    rw [gronwallBound_of_K_ne_0 hne] at hb
    simpa [Φ] using hb
  have h1 := hineq t ht
  have h2 : A * Φ t ≤ a * (Real.exp (A * t) - 1) := by
    have := mul_le_mul_of_nonneg_left hΦt hA.le
    calc A * Φ t ≤ A * (a / A * (Real.exp (A * t) - 1)) := this
      _ = a * (Real.exp (A * t) - 1) := by field_simp
  calc ‖y t‖ ≤ a + A * Φ t := h1
    _ ≤ a + a * (Real.exp (A * t) - 1) := by linarith
    _ = a * Real.exp (A * t) := by ring
    _ ≤ a * Real.exp (A * T) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 hA.le)) ha


end SqrtDiffusion.Algorithm.Execution

namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage

universe u v
variable {ι : Type u} {H : Type v} [Fintype ι] [MeasurableSpace H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)

omit [MeasurableSpace H] in
include heta hR in
/-- Pathwise bound of the baseline drift of the exact score by the unclipped drift. -/
theorem norm_baselineDrift_exact_le (t : Icc 0 (correctorClock eta h))
    (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    ‖baselineDrift hJ s h eta R z m stored (exactVarianceScore prior) t ω‖ ≤
      ‖remainingDriftField hJ s h eta z m stored prior t ω‖ := by
  rw [baselineDrift_exact_eq, norm_smul_of_nonneg (Real.exp_pos _).le]
  have hw : Real.exp (-eta * correctorInverseClock eta t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have := correctorInverseClock_nonneg heta t.2.1
    nlinarith
  calc _ ≤ 1 * ‖correctorClip R (remainingDriftField hJ s h eta z m stored prior t ω)‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = ‖correctorClip R (remainingDriftField hJ s h eta z m stored prior t ω)‖ := one_mul _
    _ ≤ _ := norm_correctorClip_le_self hR _

end SqrtDiffusion.Algorithm.Execution.CorrectorV3

