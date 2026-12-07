import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # A finite Euclidean proof truncation

This coordinate clamp is used only to construct the original global path.
It will be proved inactive along that path; it is not a sampler modification.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open scoped NNReal
variable {ι : Type*} [Fintype ι]

 def coordinateClamp (R : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => max (-R) (min R (x i)))

 omit [Fintype ι] in
 theorem coordinateClamp_apply (R : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    coordinateClamp R x i = max (-R) (min R (x i)) := rfl

 theorem coordinateClamp_lipschitz (R : ℝ) : LipschitzWith 1 (coordinateClamp (ι := ι) R) := by
  have hs : LipschitzWith 1 (fun t : ℝ => max (-R) (min R t)) :=
    (LipschitzWith.id.const_min R).const_max (-R)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖max (-R) (min R (x i)) - max (-R) (min R (y i))‖ ≤ ‖x i - y i‖
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hs.dist_le_mul (x i) (y i)

 omit [Fintype ι] in
 theorem coordinateClamp_zero {R : ℝ} (hR : 0 ≤ R) :
    coordinateClamp (ι := ι) R 0 = 0 := by
  ext i
  simp only [coordinateClamp_apply, PiLp.zero_apply, min_eq_right hR,
    max_eq_right (neg_nonpos.mpr hR)]

 theorem coordinateClamp_norm_le {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ ι) :
    ‖coordinateClamp R x‖ ≤ ‖x‖ := by
  simpa only [coordinateClamp_zero hR, dist_zero_right, NNReal.coe_one, one_mul] using
    (coordinateClamp_lipschitz R).dist_le_mul x 0

 theorem coordinateClamp_eq_self {R : ℝ} (x : EuclideanSpace ℝ ι)
    (hx : ‖x‖ ≤ R) : coordinateClamp R x = x := by
  ext i
  have hi : ‖x i‖ ≤ R := (PiLp.norm_apply_le x i).trans hx
  have hb := abs_le.mp (show |x i| ≤ R by simpa only [Real.norm_eq_abs] using hi)
  simp only [coordinateClamp_apply, min_eq_right hb.2, max_eq_right hb.1]

 omit [Fintype ι] in
 theorem coordinateClamp_abs_le {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ ι) (i : ι) :
    |coordinateClamp R x i| ≤ R := by
  rw [abs_le, coordinateClamp_apply]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

 theorem coordinateClamp_norm_bound {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ ι) :
    ‖coordinateClamp R x‖ ≤ Real.sqrt (Fintype.card ι) * R := by
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _i : ι, R^2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using coordinateClamp_abs_le hR x i) 2
    _ = Real.sqrt (Fintype.card ι) * R := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR]

end SqrtDiffusion.Diffusion
