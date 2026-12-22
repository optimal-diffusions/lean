import DiffusionLower.Revision20261203.PreprocessingGaussianSplit
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! A large principal minor of any high-rank Gaussian residual projection.
Use the checked principal-minor coefficient formula instead of adding a
new Gaussian concentration assumption. -/

open Polynomial Matrix

namespace DiffusionLower.Revision20261203

noncomputable section

theorem exists_large_principal_minor_of_projection_charpoly {m k : ℕ}
    (P : Matrix (Fin m) (Fin m) ℝ) (hk : k ≤ m)
    (hChar : P.charpoly = (X-1)^k * X^(m-k)) :
    ∃ J : Finset (Fin m), J.card=k ∧ ((2:ℝ)^m)⁻¹ ≤
      (P.submatrix (Subtype.val : J → Fin m) (Subtype.val : J → Fin m)).det := by
  let B := (Finset.univ : Finset (Fin m)).powersetCard k
  let F := fun J : Finset (Fin m) =>
    (P.submatrix (Subtype.val : J → Fin m) (Subtype.val : J → Fin m)).det
  have hCoeff := Matrix.charpoly_coeff_eq_sum_minors P k (by simpa using hk)
  simp only [Fintype.card_fin,hChar,coeff_mul_X_pow',le_rfl,ite_true,Nat.sub_self,
    coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_X,eval_one,zero_sub] at hCoeff
  have hSum : ∑ J ∈ B, F J = 1 := by
    change (-1:ℝ)^k = (-1:ℝ)^k * ∑ J ∈ B, F J at hCoeff
    exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
      (by simpa only [mul_one] using hCoeff.symm :
        (-1:ℝ)^k*(∑ J ∈ B, F J)=(-1:ℝ)^k*1))
  have hNonempty : B.Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty] at hSum
    norm_num at hSum
  let a : ℝ := ((2:ℝ)^m)⁻¹
  have ha : 0 < a := by unfold a; positivity
  by_contra! h
  have hEach (J : Finset (Fin m)) (hJ : J ∈ B) : F J < a :=
    h J (Finset.mem_powersetCard.mp hJ).2
  have H := Finset.sum_lt_sum_of_nonempty hNonempty (fun J hJ => hEach J hJ)
  change (∑ J ∈ B, F J) < ∑ _ ∈ B, a at H
  rw [hSum,Finset.sum_const,nsmul_eq_mul] at H
  have hCard : (B.card:ℝ) ≤ (2:ℝ)^m := by
    exact_mod_cast (show B.card ≤ 2^m from by
      have hSub : B ⊆ (Finset.univ : Finset (Fin m)).powerset := fun J hJ =>
        Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hJ).1
      simpa using Finset.card_le_card hSub)
  have hA : (B.card:ℝ)*a ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hCard ha.le).trans_eq ?_
    unfold a
    exact mul_inv_cancel₀ (by positivity)
  exact (not_lt_of_ge hA) H

theorem gaussian_projection_charpoly {m : ℕ}
    (P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hP : GaussianResidualProjection P) :
    let k := Module.finrank ℝ (LinearMap.range P.toLinearMap)
    P.toLinearMap.charpoly = (X-1)^k * X^(m-k) := by
  intro k
  have hIdem : IsIdempotentElem P.toLinearMap := by
    change P.toLinearMap * P.toLinearMap = P.toLinearMap
    apply LinearMap.ext
    intro x
    exact hP.idem x
  have hRank := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
  have hRank' : k+Module.finrank ℝ (LinearMap.ker P.toLinearMap)=m := by simpa [k] using hRank
  have hk : Module.finrank ℝ (LinearMap.ker P.toLinearMap)=m-k := by omega
  have hProj := (LinearMap.isProj_range_iff_isIdempotentElem _).2 hIdem
  rw [hProj.eq_conj_prodMap,LinearEquiv.charpoly_conj,LinearMap.charpoly_prodMap]
  change (1 : Module.End ℝ (LinearMap.range P.toLinearMap)).charpoly*
    (0 : Module.End ℝ (LinearMap.ker P.toLinearMap)).charpoly = _
  rw [LinearMap.charpoly_one,LinearMap.charpoly_zero,hk]

end
end DiffusionLower.Revision20261203
