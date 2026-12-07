import SqrtDiffusion.November.PersistenceFlowVolume

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Jacobi's formula along left-multiplicative variational equations, including singular times. -/
theorem persistence_det_deriv_matrix [DecidableEq ι] {J : ℝ → Matrix ι ι ℝ}
    {A : Matrix ι ι ℝ} {t : ℝ} {S : Set ℝ}
    (hd : HasDerivWithinAt J (A * J t) S t) :
    HasDerivWithinAt (fun r => (J r).det) (A.trace * (J t).det) S t := by
  let d : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    ⟨Matrix.detRowAlternating.toMultilinearMap, continuous_id.matrix_det⟩
  have H := (d.hasFDerivAt (J t)).comp_hasDerivWithinAt t hd
  change HasDerivWithinAt (fun r => (J r).det) (d.linearDeriv (J t) (A * J t)) S t at H
  convert H using 1
  refine Eq.trans ?_ (d.linearDeriv_apply (J t) (A * J t)).symm
  rw [Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have row : (A * J t) i = ∑ k, A i k • J t k := by
    ext j
    simp [Matrix.mul_apply,Finset.sum_apply]
  rw [row]
  exact (Matrix.det_updateRow_sum (J t) i (A i)).symm

end SqrtDiffusion.November
