import DiffusionLower.CurrentManuscript.OccupationSourceWeight
import SqrtDiffusion.November.CorrectedDriverLocalStein

/-! Actual a.e. derivatives of the clipped weight, distinct from the total-derivative fallback. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped NNReal
open SqrtDiffusion.Channel SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_clipped_lipschitz_on_balls (S : E → ℝ) (hS : ∀x,0≤S x)
    {rate q : ℝ} (hr : 0≤rate) (hq : 0≤q)
    (loc : ∀R : ℝ,∃L,LipschitzOnWith L S (closedBall 0 R)) :
    ∀R : ℝ,∃L,LipschitzOnWith L (fun x => exp (min (rate*S x) (3*q))) (closedBall 0 R) := by
  intro R
  obtain ⟨K,ks⟩ := loc R
  obtain ⟨C,ce⟩ := (Real.contDiff_exp (n:=1)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc 0 (3*q)) isCompact_Icc
  let L := (C:ℝ)*rate*K
  have hp : 0≤L := by dsimp [L]; positivity
  refine ⟨⟨L,hp⟩,lipschitzOnWith_iff_norm_sub_le.2 ?_⟩
  intro x hx y hy
  let m := fun z => min (rate*S z) (3*q)
  have mem z : m z∈Icc 0 (3*q) :=
    ⟨le_min (mul_nonneg hr (hS z)) (by positivity),min_le_right _ _⟩
  have hExp : ‖exp (m x)-exp (m y)‖≤C*‖m x-m y‖ := ce.dist_le_mul _ (mem x) _ (mem y)
  have hMin : ‖m x-m y‖≤‖rate*S x-rate*S y‖ := by
    simpa only [m,id_eq,dist_eq_norm,NNReal.coe_one,one_mul] using
      ((LipschitzWith.id.min_const (3*q)).dist_le_mul (rate*S x) (rate*S y))
  rw [←mul_sub,norm_mul,Real.norm_of_nonneg hr] at hMin
  have hBound := (hExp.trans (mul_le_mul_of_nonneg_left
    (hMin.trans (mul_le_mul_of_nonneg_left (ks.dist_le_mul x hx y hy) hr)) C.coe_nonneg))
  change ‖exp (m x)-exp (m y)‖≤L*‖x-y‖
  rw [dist_eq_norm] at hBound
  exact hBound.trans_eq (by dsimp [L]; ring)

theorem occupation_clipped_actual_derivative_ae (μ : Measure E) [IsProbabilityMeasure μ]
    (u : ℝ) (S : E → ℝ) (hS : ∀x,0≤S x) {rate q : ℝ} (hr : 0≤rate) (hq : 0≤q)
    (loc : ∀R : ℝ,∃L,LipschitzOnWith L S (closedBall 0 R)) :
    ∀ᵐx∂outputLaw μ u,
      DifferentiableAt ℝ (fun z => exp (min (rate*S z) (3*q))) x ∧
      ∀v : E,∀D : ℝ,HasLineDerivAt ℝ S D x v →
        HasLineDerivAt ℝ (fun z => exp (min (rate*S z) (3*q)))
          ((if rate*S x<3*q then rate*exp (rate*S x) else 0)*D) x v := by
  have hAE := differentiable_ae_local_channel μ u _ (occupation_clipped_lipschitz_on_balls S hS hr hq loc)
  filter_upwards [hAE] with x hx
  refine ⟨hx,?_⟩
  intro v D hD
  have hh := hx.hasFDerivAt.hasLineDerivAt v
  have hEq := hh.lineDeriv.symm.trans (occupation_source_clipped_line_derivative S rate q x v hD)
  exact hh.congr_deriv hEq

end DiffusionLower.CurrentManuscript
