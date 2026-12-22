import DiffusionLower.CurrentManuscript.OccupationDivergence
import DiffusionLower.CurrentManuscript.OccupationFourthIdentity

/-! The second coordinate divergence sign in G41. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 650000

theorem occupation_stein_coordinate_line_differentiable
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (u : ℝ) (z v : E) :
    LineDifferentiableAt ℝ (fun y => ⟪v,posteriorSteinVector μ u y⟫_ℝ) z v := by
  let N := normalizer μ u
  let A := fun t : ℝ => posteriorSteinCoordinate μ u (z+t • v) v
  let n := fun t : ℝ => N (z+t • v)
  have hN := (hasFDerivAt_normalizer μ hμ u z).hasLineDerivAt v
  have hF := (density_flux_directional_derivative μ hμ u z v).2
  change HasDerivAt n _ 0 at hN
  change HasDerivAt (fun t => n t*A t) _ 0 at hF
  have hn0 : n 0≠0 := by simpa only [n,N,zero_smul,add_zero] using (normalizer_pos μ u z).ne'
  have hQ := hF.div hN hn0
  have hEq : ((fun t => n t*A t)/n)=A := by
    funext t
    exact mul_div_cancel_left₀ _ (normalizer_pos μ u (z+t • v)).ne'
  rw [hEq] at hQ
  change DifferentiableAt ℝ (fun t => ⟪v,posteriorSteinVector μ u (z+t • v)⟫_ℝ) 0
  simpa only [A,posteriorSteinCoordinate_eq_inner] using hQ.differentiableAt

omit [Fintype ι] in
private theorem occupation_line_derivative_sub {F G : E → ℝ} {z v : E}
    (hF : LineDifferentiableAt ℝ F z v) (hG : LineDifferentiableAt ℝ G z v) :
    lineDeriv ℝ (fun y => F y-G y) z v=lineDeriv ℝ F z v-lineDeriv ℝ G z v := by
  change DifferentiableAt ℝ (fun t => F (z+t • v)) 0 at hF
  change DifferentiableAt ℝ (fun t => G (z+t • v)) 0 at hG
  exact (hF.hasDerivAt.sub hG.hasDerivAt).deriv

theorem occupation_third_moment_divergence (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    (∑i,lineDeriv ℝ (fun y => ⟪EuclideanSpace.basisFun ι ℝ i,
      occupationThirdMoment μ u y⟫_ℝ) z (EuclideanSpace.basisFun ι ℝ i))=
      occupationFourthVariance μ u z-2*covarianceEnergy μ u z := by
  classical
  let e := EuclideanSpace.basisFun ι ℝ
  have dCr := (hasFDerivAt_posteriorCovariance_centered μ hμ u z).clm_apply
    ((hasFDerivAt_id z).sub (hasFDerivAt_posteriorMean μ hμ u z))
  have hRow i : lineDeriv ℝ (fun y => ⟪e i,occupationThirdMoment μ u y⟫_ℝ) z (e i)=
      lineDeriv ℝ (fun y => ⟪e i,posteriorCovariance μ u y (y-posteriorMean μ u y)⟫_ℝ) z (e i)-
        lineDeriv ℝ (fun y => ⟪e i,posteriorSteinVector μ u y⟫_ℝ) z (e i) := by
    let F : E → E := fun y => posteriorCovariance μ u y (y-posteriorMean μ u y)
    have hF : DifferentiableAt ℝ F z := dCr.differentiableAt
    have hC : LineDifferentiableAt ℝ (fun y => ⟪e i,F y⟫_ℝ) z (e i) :=
      ((innerSL ℝ (e i)).differentiableAt.comp z hF).lineDifferentiableAt
    have hA := occupation_stein_coordinate_line_differentiable μ hμ u z (e i)
    have hEq : (fun y => ⟪e i,occupationThirdMoment μ u y⟫_ℝ)=
        (fun y => ⟪e i,F y⟫_ℝ-⟪e i,posteriorSteinVector μ u y⟫_ℝ) := by
      funext y
      rw [occupation_stein_third_decomposition,inner_sub_right]
      dsimp [F]
      ring
    rw [hEq]
    exact occupation_line_derivative_sub hC hA
  change (∑i,lineDeriv ℝ (fun y => ⟪e i,occupationThirdMoment μ u y⟫_ℝ) z (e i))=_
  simp_rw [hRow,Finset.sum_sub_distrib]
  have hCr := occupation_covariance_residual_divergence μ hμ u z
  have hStein := physical_stein_pointwise μ hμ u z
  have hF := occupation_fisher_fourth_decomposition μ hμ u z
  have hSym := posteriorCovariance_symmetric μ u z (z-posteriorMean μ u z) (z-posteriorMean μ u z)
  rw [occupation_stein_third_decomposition,inner_sub_right,←hSym] at hStein
  change _ = _ at hCr
  dsimp only [e] at *
  linarith only [hCr,hStein,hF]

end DiffusionLower.CurrentManuscript
