import DiffusionLower.Cloud.BallDensityBounds
import DiffusionLower.Cloud.L2PoincareExtension

/-!
# Inward dilation and an actual compact differentiable test

The original energy is used only inside the original conditioning ball.
No regularity or integrability of the derivative outside that ball is used.
-/

open MeasureTheory Metric InnerProductSpace Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace DiffusionLower.Cloud
noncomputable section
variable {m : ℕ}

theorem gradient_mul_of_differentiable {f g : Euc m → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Euc m) :
    gradient (fun y => f y * g y) x =
      g x • gradient f x + f x • gradient g x := by
  apply (toDual ℝ (Euc m)).injective
  rw [map_add, map_smul, map_smul, toDual_gradient, toDual_gradient, toDual_gradient]
  change fderiv ℝ (f * g) x = _
  rw [fderiv_mul (hf x) (hg x)]
  exact add_comm _ _

theorem gradient_comp_const_smul {f : Euc m → ℝ} (hf : Differentiable ℝ f)
    (a : ℝ) (x : Euc m) :
    gradient (fun y => f (a • y)) x = a • gradient f (a • x) := by
  apply (toDual ℝ (Euc m)).injective
  rw [map_smul, toDual_gradient, toDual_gradient]
  have h := (hf (a • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul a)
  change fderiv ℝ (f ∘ HSMul.hSMul a) x = _
  rw [h.fderiv]
  ext v
  simp

private def shrinkBump (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (ha1 : a < 1) :
    ContDiffBump (0 : Euc m) where
  rIn := (R + R / a) / 2
  rOut := R / a
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : R < R / a := (lt_div_iff₀ ha).mpr (by nlinarith)
    linarith

/-- The actual plateau is one on a neighborhood of the full conditioning ball. -/
private theorem shrinkBump_eventually_one {R a : ℝ} (hR : 0 < R)
    (ha : 0 < a) (ha1 : a < 1) {x : Euc m} (hx : x ∈ closedBall (0 : Euc m) R) :
    shrinkBump R a hR ha ha1 =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
  apply ContDiffBump.eventuallyEq_one_of_mem_ball
  have hxR : ‖x‖ ≤ R := by simpa using hx
  have h : R < R / a := (lt_div_iff₀ ha).mpr (by nlinarith)
  change ‖x - 0‖ < (R + R / a) / 2
  simp only [sub_zero]
  linarith

/-- Genuine compact test for the inwardly rescaled original function. -/
def shrunkTest (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (ha1 : a < 1)
    (f : Euc m → ℝ) (x : Euc m) : ℝ :=
  f (a • x) * shrinkBump R a hR ha ha1 x

theorem differentiable_shrunkTest {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (ha1 : a < 1)
    {f : Euc m → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (shrunkTest R a hR ha ha1 f) :=
  (hf.comp (differentiable_id.const_smul a)).mul
    (((shrinkBump R a hR ha ha1).contDiff : ContDiff ℝ ∞ _).differentiable (by simp))

theorem hasCompactSupport_shrunkTest {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (ha1 : a < 1)
    (f : Euc m → ℝ) : HasCompactSupport (shrunkTest R a hR ha ha1 f) :=
  (shrinkBump R a hR ha ha1).hasCompactSupport.mul_left

theorem shrunkTest_eventuallyEq {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (ha1 : a < 1)
    (f : Euc m → ℝ) {x : Euc m} (hx : x ∈ closedBall (0 : Euc m) R) :
    shrunkTest R a hR ha ha1 f =ᶠ[𝓝 x] (fun y => f (a • y)) := by
  filter_upwards [shrinkBump_eventually_one hR ha ha1 hx] with y hy
  simp [shrunkTest, hy]

theorem gradient_shrunkTest_on_ball {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (ha1 : a < 1)
    {f : Euc m → ℝ} (hf : Differentiable ℝ f)
    {x : Euc m} (hx : x ∈ closedBall (0 : Euc m) R) :
    gradient (shrunkTest R a hR ha ha1 f) x = a • gradient f (a • x) := by
  rw [(shrunkTest_eventuallyEq hR ha ha1 f hx).gradient_eq]
  exact gradient_comp_const_smul hf a x

private theorem memLp_two_comp_smul {g : Euc m → Euc m}
    (hg : Measurable g) (hgp : MemLp g 2 volume) {a : ℝ} (ha : a ≠ 0) :
    MemLp (fun x => g (a • x)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (hg.comp (show Measurable (fun x : Euc m => a • x) from
      by fun_prop)).aestronglyMeasurable).mpr
  exact ((memLp_two_iff_integrable_sq_norm hgp.aestronglyMeasurable).mp hgp).comp_smul ha

set_option maxHeartbeats 800000 in
/-- The entire compact test has finite ordinary-volume gradient energy, derived
from the energy on the original ball. -/
theorem memLp_gradient_shrunkTest {σ R a : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (ha : 0 < a) (ha1 : a < 1) (c : Euc m) {f : Euc m → ℝ}
    (hf : Differentiable ℝ f) (henergy : Integrable (fun y => ‖gradient f y‖ ^ 2)
      (ballCond c σ R)) :
    MemLp (gradient (shrunkTest R a hR ha ha1 f)) 2 volume := by
  let χ := shrinkBump R a hR ha ha1 (m := m)
  let B := closedBall (0 : Euc m) R
  have hgrad : MemLp (gradient f) 2 (ballCond c σ R) :=
    (memLp_two_iff_integrable_sq_norm (measurable_gradient f).aestronglyMeasurable).mpr henergy
  obtain ⟨C, hC, hdom⟩ := volume_ball_le_ballCond hσ hR c
  have hl : MemLp (gradient f) 2 (volume.restrict B) :=
    hgrad.of_measure_le_smul hC hdom
  have hgi : MemLp (B.indicator (gradient f)) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall).mpr hl
  have hcomp := memLp_two_comp_smul ((measurable_gradient f).indicator measurableSet_closedBall)
    hgi ha.ne'
  have hχdiff : Differentiable ℝ (χ : Euc m → ℝ) := (χ.contDiff : ContDiff ℝ ∞ (χ : Euc m → ℝ)).differentiable (by simp)
  have hfdiff : Differentiable ℝ (fun x => f (a • x)) :=
    hf.comp (differentiable_id.const_smul a)
  have hma : Measurable (fun x : Euc m => gradient f (a • x)) :=
    (measurable_gradient f).comp (by fun_prop)
  have hmas : Measurable (fun x : Euc m => a • gradient f (a • x)) :=
    hma.const_smul a
  have hcompa : MemLp (fun x => a • B.indicator (gradient f) (a • x)) 2 volume :=
    hcomp.const_smul a
  have hfirst : MemLp (fun x => χ x • (a • gradient f (a • x))) 2 volume := by
    apply hcompa.of_le (χ.continuous.measurable.smul hmas).aestronglyMeasurable
    filter_upwards with x
    by_cases hx : χ x = 0
    · simp [hx]
    · have hxb : x ∈ ball (0 : Euc m) (R / a) := by
        change x ∈ ball (0 : Euc m) χ.rOut
        rw [← χ.support_eq]
        exact hx
      have hxa : a • x ∈ B := by
        have hnorm : ‖x‖ < R / a := by simpa using hxb
        change ‖a • x - 0‖ ≤ R
        rw [sub_zero, norm_smul, Real.norm_of_nonneg ha.le]
        exact le_of_lt (by simpa only [mul_comm] using (lt_div_iff₀ ha).mp hnorm)
      rw [Set.indicator_of_mem hxa]
      change ‖χ x • (a • gradient f (a • x))‖ ≤ ‖a • gradient f (a • x)‖
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg (a • gradient f (a • x))) χ.le_one
  have hsecond : MemLp (fun x => f (a • x) • gradient (χ : Euc m → ℝ) x) 2 volume := by
    have htest : OAI.LeanBlast.KLS.IsTestFunction (χ : Euc m → ℝ) := ⟨χ.contDiff, χ.hasCompactSupport⟩
    exact (hfdiff.continuous.smul htest.continuous_gradient).memLp_of_hasCompactSupport
      htest.hasCompactSupport_gradient.smul_left
  convert hfirst.add hsecond using 1
  funext x
  change gradient (fun y => f (a • y) * χ y) x =
    χ x • (a • gradient f (a • x)) + f (a • x) • gradient (χ : Euc m → ℝ) x
  rw [gradient_mul_of_differentiable hfdiff hχdiff, gradient_comp_const_smul hf]

end
end DiffusionLower.Cloud
