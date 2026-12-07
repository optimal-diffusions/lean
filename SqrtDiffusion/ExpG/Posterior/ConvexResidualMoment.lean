import SqrtDiffusion.Posterior.ConvexResidualMoment
import SqrtDiffusion.ExpG.Posterior.HellingerCommonCentre
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Honest common-center moments for the convex combination of two residuals -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Posterior
variable {θ : ℝ}
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Integrability is transferred before comparing the integrals. -/
theorem common_exp_moment_convex_residual {μ : Measure Ω}
    (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U)
    (r0 r1 : EuclideanSpace ℝ ι) {D W lam : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 32)
    (hlam : lam∈Icc (0:ℝ) 1) (hW : ‖r1-r0‖^2≤W)
    (hI : Integrable (fun y => Real.exp (((2*θ/5))*eulerTiltStatistic r0 (U y))) μ)
    (hM : (∫ y, Real.exp (((2*θ/5))*eulerTiltStatistic r0 (U y)) ∂μ)≤Real.exp D) :
    Integrable (fun y => Real.exp (((θ/5))*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y))) μ ∧
    (∫ y, Real.exp (((θ/5))*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y)) ∂μ)≤
      Real.exp (D+W/320) := by
  have hp (y : Ω) : ((θ/5))*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y)≤
      W/320+((2*θ/5))*eulerTiltStatistic r0 (U y) := by
    have h1 := mul_le_mul_of_nonneg_left (eulerTiltStatistic_convex_residual_le r0 r1 (U y) hlam)
      (by positivity : (0:ℝ) ≤ θ/5)
    have hW0 : 0 ≤ W := (sq_nonneg _).trans hW
    nlinarith
  have hm : Measurable (fun y => Real.exp (((θ/5))*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y))) :=
    ((measurable_eulerTiltStatistic _ hUm).const_mul _).exp
  have hb := hI.const_mul (Real.exp (W/320))
  have hle (y : Ω) : Real.exp (((θ/5))*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y))≤
      Real.exp (W/320)*Real.exp (((2*θ/5))*eulerTiltStatistic r0 (U y)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hp y)
  have hi : Integrable (fun y => Real.exp (((θ/5))*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y))) μ := by
    refine hb.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)];exact hle y
  refine ⟨hi,?_⟩
  calc _ ≤ ∫ y, Real.exp (W/320)*Real.exp (((2*θ/5))*eulerTiltStatistic r0 (U y)) ∂μ :=
         integral_mono hi hb hle
       _ = Real.exp (W/320)*(∫ y, Real.exp (((2*θ/5))*eulerTiltStatistic r0 (U y)) ∂μ) :=
         integral_const_mul _ _
       _ ≤ Real.exp (W/320)*Real.exp D := mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)
       _ = _ := by rw [←Real.exp_add];congr 1;ring

end SqrtDiffusion.RhoJ.ExpG

