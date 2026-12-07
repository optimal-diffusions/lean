import SqrtDiffusion.Posterior.HellingerCommonCentre

/-! # Honest common-center moments for the convex combination of two residuals -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Posterior
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- Young's inequality changes the residual without a dimension-dependent norm bound on it. -/
theorem eulerTiltStatistic_convex_residual_le (r0 r1 v : EuclideanSpace ℝ ι)
    {lam : ℝ} (hlam : lam∈Icc (0:ℝ) 1) :
    eulerTiltStatistic ((1-lam) • r0+lam • r1) v≤
      2*eulerTiltStatistic r0 v+‖r1-r0‖^2/2 := by
  have he : (1-lam) • r0+lam • r1=r0+lam • (r1-r0) := by module
  have hi : |⟪(1-lam) • r0+lam • r1,v⟫|≤|⟪r0,v⟫|+‖r1-r0‖*‖v‖ := by
    rw [he,inner_add_left,inner_smul_left]
    simp only [conj_trivial]
    calc _ ≤ |⟪r0,v⟫|+|lam*⟪r1-r0,v⟫| := abs_add_le _ _
         _ = |⟪r0,v⟫|+lam*|⟪r1-r0,v⟫| := by rw [abs_mul,abs_of_nonneg hlam.1]
         _ ≤ |⟪r0,v⟫|+|⟪r1-r0,v⟫| := by
           nlinarith [mul_le_mul_of_nonneg_right hlam.2 (abs_nonneg ⟪r1-r0,v⟫)]
         _ ≤ _ := add_le_add (le_refl |⟪r0,v⟫|) (abs_real_inner_le_norm (r1-r0) v)
  unfold eulerTiltStatistic
  nlinarith [sq_nonneg (‖v‖-‖r1-r0‖),abs_nonneg ⟪r0,v⟫]

/-- Integrability is transferred before comparing the integrals. -/
theorem common_exp_moment_convex_residual {μ : Measure Ω}
    (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U)
    (r0 r1 : EuclideanSpace ℝ ι) {D W lam : ℝ}
    (hlam : lam∈Icc (0:ℝ) 1) (hW : ‖r1-r0‖^2≤W)
    (hI : Integrable (fun y => Real.exp ((1/80)*eulerTiltStatistic r0 (U y))) μ)
    (hM : (∫ y, Real.exp ((1/80)*eulerTiltStatistic r0 (U y)) ∂μ)≤Real.exp D) :
    Integrable (fun y => Real.exp ((1/160)*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y))) μ ∧
    (∫ y, Real.exp ((1/160)*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y)) ∂μ)≤
      Real.exp (D+W/320) := by
  have hp (y : Ω) : (1/160)*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y)≤
      W/320+(1/80)*eulerTiltStatistic r0 (U y) := by
    nlinarith [eulerTiltStatistic_convex_residual_le r0 r1 (U y) hlam]
  have hm : Measurable (fun y => Real.exp ((1/160)*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y))) :=
    ((measurable_eulerTiltStatistic _ hUm).const_mul _).exp
  have hb := hI.const_mul (Real.exp (W/320))
  have hle (y : Ω) : Real.exp ((1/160)*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y))≤
      Real.exp (W/320)*Real.exp ((1/80)*eulerTiltStatistic r0 (U y)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hp y)
  have hi : Integrable (fun y => Real.exp ((1/160)*eulerTiltStatistic ((1-lam) • r0+lam • r1) (U y))) μ := by
    refine hb.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)];exact hle y
  refine ⟨hi,?_⟩
  calc _ ≤ ∫ y, Real.exp (W/320)*Real.exp ((1/80)*eulerTiltStatistic r0 (U y)) ∂μ :=
         integral_mono hi hb hle
       _ = Real.exp (W/320)*(∫ y, Real.exp ((1/80)*eulerTiltStatistic r0 (U y)) ∂μ) :=
         integral_const_mul _ _
       _ ≤ Real.exp (W/320)*Real.exp D := mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)
       _ = _ := by rw [←Real.exp_add];congr 1;ring

end SqrtDiffusion.Posterior
