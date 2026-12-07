import SqrtDiffusion.November.PersistenceTransportInjection
import Mathlib.Analysis.InnerProductSpace.Spectrum

open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Hilbert--Schmidt energy in operator form, independent of basis. -/
def transportHS (M : E→L[ℝ]E) : ℝ :=
  LinearMap.trace ℝ E (M.toLinearMap.adjoint.comp M.toLinearMap)

theorem transportHS_basis {κ : Type*} [Fintype κ] (M : E→L[ℝ]E) (b : OrthonormalBasis κ ℝ E) :
    transportHS M=∑ i,‖M (b i)‖^2 := by
  rw [transportHS,LinearMap.trace_eq_sum_inner _ b]
  simp [LinearMap.adjoint_inner_right]

/-- The divergence term cancels the linear part of the log absolute
Jacobian, even for nonsymmetric perturbations. The remainder is
dimension-free. -/
theorem transport_log_jacobian (M : E→L[ℝ]E) (small : ‖M‖≤1/2) :
    let J := ContinuousLinearMap.id ℝ E+M
    J.toLinearMap.det≠0 ∧ operatorTrace M-log |J.toLinearMap.det|≤2*transportHS M := by
  classical
  intro J
  let T := J.toLinearMap
  let G := T.adjoint.comp T
  have sym : G.IsSymmetric := T.isSymmetric_adjoint_comp_self
  let e := sym.eigenvectorBasis rfl
  let d := fun i => ‖T (e i)‖
  have meng i : ‖M (e i)‖≤1/2 := by
    simpa using (M.le_opNorm (e i)).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  have dist i : |d i-1|≤‖M (e i)‖ := by
    have b := abs_norm_sub_norm_le (T (e i)) (e i)
    simpa [d,T,J] using b
  have dpos i : 0<d i := by linarith [(abs_le.mp (dist i)).1,meng i]
  have eig i : sym.eigenvalues rfl i=(d i)^2 := by
    have h := congrArg (fun x => ⟪e i,x⟫_ℝ) (sym.apply_eigenvectorBasis rfl i)
    change ⟪e i,T.adjoint (T (e i))⟫_ℝ=⟪e i,(sym.eigenvalues rfl i) • e i⟫_ℝ at h
    simpa [d,LinearMap.adjoint_inner_right,real_inner_smul_right,real_inner_self_eq_norm_sq] using h.symm
  have da : T.adjoint.det=T.det := by
    rw [←LinearMap.det_toMatrix e.toBasis T.adjoint,←LinearMap.det_toMatrix e.toBasis T,
      LinearMap.toMatrix_adjoint e e,Matrix.det_conjTranspose]
    rfl
  have prod : |T.det|=∏ i,d i := by
    apply (sq_eq_sq₀ (abs_nonneg _) (Finset.prod_nonneg fun _ _ => (dpos _).le)).mp
    rw [sq_abs,←Finset.prod_pow]
    have spec := sym.det_eq_prod_eigenvalues rfl
    change (T.adjoint.comp T).det = _ at spec
    rw [LinearMap.det_comp,da] at spec
    simpa [eig,pow_two] using spec
  have nz := Finset.prod_pos (s:=Finset.univ) (fun i _ => dpos i)
  have detpos : 0 < |T.det| := prod.symm ▸ nz
  refine ⟨abs_pos.mp detpos,?_⟩
  change LinearMap.trace ℝ E M.toLinearMap-log |T.det| ≤ _
  rw [prod,Real.log_prod (fun i _ => (dpos i).ne'),LinearMap.trace_eq_sum_inner _ e,
    ←Finset.sum_sub_distrib,transportHS_basis M e,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have cs := real_inner_le_norm (e i) (T (e i))
  change ⟪e i,e i+M (e i)⟫_ℝ≤‖e i‖*d i at cs
  simp only [inner_add_right,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,one_mul] at cs
  have dl : 1/2≤d i := by linarith [(abs_le.mp (dist i)).1,meng i]
  have ds : (d i-1)^2≤‖M (e i)‖^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (dist i) 2
  have loglo := one_sub_inv_le_log_of_pos (dpos i)
  have alg : d i-1-(1-(d i)⁻¹)=(d i-1)^2/d i := by field_simp [(dpos i).ne']
  have bd : (d i-1)^2/d i≤2*(d i-1)^2 := by
    apply (div_le_iff₀ (dpos i)).mpr
    nlinarith only [mul_nonneg (sq_nonneg (d i-1)) (sub_nonneg.mpr dl)]
  change ⟪e i,M (e i)⟫_ℝ-log (d i)≤2*‖M (e i)‖^2
  linarith only [cs,ds,loglo,alg,bd]
end SqrtDiffusion.November
