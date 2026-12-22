import DiffusionLower.Revision20261203.PreprocessingLabeledRealPrior
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Exact physical joining and splitting of label and payload blocks.
The standard Euclidean noise does not rescale either block. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

variable {r m : ℕ}

abbrev physicalBlockSplit (r m : ℕ) : Euc (r+m) ≃L[ℝ] Euc r × Euc m :=
  EuclideanSpace.finAddEquivProd

def physicalBlockSplitIsometry (r m : ℕ) :
    Euc (r+m) ≃ₗᵢ[ℝ] WithLp 2 (Euc r × Euc m) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin r ⊕ Fin m => ℝ))

theorem physicalBlockSplit_volume (r m : ℕ) :
    MeasurePreserving (physicalBlockSplit r m) := by
  have h1 : MeasurePreserving (physicalBlockSplitIsometry r m) :=
    (physicalBlockSplitIsometry r m).measurePreserving
  have h2 : MeasurePreserving (@WithLp.ofLp 2 (Euc r × Euc m)) :=
    WithLp.volume_preserving_ofLp (Euc r) (Euc m)
  exact h2.comp h1

theorem physicalBlockSplit_norm_sq (z : Euc (r+m)) :
    ‖z‖^2=‖(physicalBlockSplit r m z).1‖^2+‖(physicalBlockSplit r m z).2‖^2 := by
  rw [← (physicalBlockSplitIsometry r m).norm_map z,WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem gaussianKernel_physicalBlockSplit {t : ℝ} (ht : 0 < t) (z : Euc (r+m)) :
    gaussianKernel (r+m) t z = gaussianKernel r t (physicalBlockSplit r m z).1 *
      gaussianKernel m t (physicalBlockSplit r m z).2 := by
  unfold gaussianKernel
  have hBase : 0 < 2*Real.pi*t := by positivity
  rw [physicalBlockSplit_norm_sq z, Nat.cast_add]
  rw [show -((r:ℝ)+m)/2=-(r:ℝ)/2+ -(m:ℝ)/2 by ring,
    Real.rpow_add hBase]
  rw [show -(‖(physicalBlockSplit r m z).1‖^2+‖(physicalBlockSplit r m z).2‖^2)/(2*t)=
      -‖(physicalBlockSplit r m z).1‖^2/(2*t)+ -‖(physicalBlockSplit r m z).2‖^2/(2*t) by ring,
    Real.exp_add]
  ac_rfl

theorem physical_split_smoothed_refProd_density
    (A : Measure (Euc r)) (B : Measure (Euc m))
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {t : ℝ} (ht : 0 < t)
    (z : Euc (r+m)) :
    smoothedDensity ((A.prod B).map (physicalBlockSplit r m).symm) t z =
      smoothedDensity A t (physicalBlockSplit r m z).1 *
      smoothedDensity B t (physicalBlockSplit r m z).2 := by
  let e := physicalBlockSplit r m
  let F := fun v : Euc (r+m) => gaussianKernel (r+m) t (z-v)
  have hF : Measurable F := by unfold F gaussianKernel; fun_prop
  have H (p : Euc r × Euc m) : F (e.symm p)=
      gaussianKernel r t ((e z).1-p.1)*gaussianKernel m t ((e z).2-p.2) := by
    unfold F
    rw [gaussianKernel_physicalBlockSplit ht]
    change gaussianKernel r t (e (z-e.symm p)).1*gaussianKernel m t (e (z-e.symm p)).2=_
    rw [map_sub,e.apply_symm_apply]
    rfl
  change (∫ v, F v ∂(A.prod B).map e.symm)=_
  rw [integral_map e.symm.continuous.measurable.aemeasurable hF.aestronglyMeasurable]
  simp_rw [H]
  exact integral_prod_mul (fun x : Euc r => gaussianKernel r t ((e z).1-x))
    (fun x : Euc m => gaussianKernel m t ((e z).2-x))

end
end DiffusionLower.Revision20261203
