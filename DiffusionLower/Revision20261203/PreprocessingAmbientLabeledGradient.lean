import DiffusionLower.Revision20261203.PreprocessingLabeledDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Split ambient derivative of the actual labeled Gibbs density ratio.
The Euclidean norm is the genuine sum of the two squared score norms. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

variable {r m : ℕ}

private theorem split_joint_derivative {F : Euc r × Euc m → ℝ}
    {p : Euc r × Euc m} {A : Euc r →L[ℝ] ℝ} {B : Euc m →L[ℝ] ℝ}
    (hF : DifferentiableAt ℝ F p)
    (hA : HasFDerivAt (fun y => F (y,p.2)) A p.1)
    (hB : HasFDerivAt (fun y => F (p.1,y)) B p.2) :
    HasFDerivAt F (A.comp (ContinuousLinearMap.fst ℝ (Euc r) (Euc m))+
      B.comp (ContinuousLinearMap.snd ℝ (Euc r) (Euc m))) p := by
  let L := fderiv ℝ F p
  have h := hF.hasFDerivAt
  have hL : L.comp (ContinuousLinearMap.inl ℝ (Euc r) (Euc m))=A :=
    (h.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).unique hA
  have hR : L.comp (ContinuousLinearMap.inr ℝ (Euc r) (Euc m))=B :=
    (h.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).unique hB
  have he : L = A.comp (ContinuousLinearMap.fst ℝ (Euc r) (Euc m))+
      B.comp (ContinuousLinearMap.snd ℝ (Euc r) (Euc m)) := by
    apply ContinuousLinearMap.ext
    intro v
    change L v=A v.1+B v.2
    have hsplit : ((v.1,0) : Euc r × Euc m)+(0,v.2)=v := by cases v; simp
    have h1 : L (v.1,0)=A v.1 := congrArg (fun C => C v.1) hL
    have h2 : L (0,v.2)=B v.2 := congrArg (fun C => C v.2) hR
    calc
      _ = L (((v.1,0) : Euc r × Euc m)+(0,v.2)) := congrArg L hsplit.symm
      _ = _ := by rw [map_add,h1,h2]
  rw [← he]
  exact h

variable {I : Type*} [Fintype I] [Nonempty I]

def labeledAmbientRelativeGradient (c : I → Euc r)
    (f : I → Euc m → ℝ) (u : I → Euc m → Euc m)
    (t : ℝ) (z : Euc (r+m)) : Euc (r+m) :=
  let p := physicalBlockSplit r m z
  (physicalBlockSplitIsometry r m).symm
    (WithLp.toLp 2 (denseJointLabelRelativeGradient c f t p.1 p.2,
      denseJointPayloadRelativeGradient c u t p.1 p.2))

omit [Nonempty I] in
theorem labeledAmbientRelativeGradient_norm_sq (c : I → Euc r)
    (f : I → Euc m → ℝ) (u : I → Euc m → Euc m)
    (t : ℝ) (z : Euc (r+m)) :
    ‖labeledAmbientRelativeGradient c f u t z‖^2=
      ‖denseJointLabelRelativeGradient c f t (physicalBlockSplit r m z).1 (physicalBlockSplit r m z).2‖^2+
      ‖denseJointPayloadRelativeGradient c u t (physicalBlockSplit r m z).1 (physicalBlockSplit r m z).2‖^2 := by
  unfold labeledAmbientRelativeGradient
  rw [(physicalBlockSplitIsometry r m).symm.norm_map,WithLp.prod_norm_sq_eq_of_L2]
  rfl

theorem actual_ambient_labeled_ratio_hasFDerivAt (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (μ : Measure (Euc m)) [IsProbabilityMeasure μ]
    (hM : MemLp id 2 μ) (hN : ∀ i, MemLp id 2 (ν i)) {t : ℝ} (ht : 0 < t)
    (z : Euc (r+m)) :
    HasFDerivAt (nativeDensityRatio (ambientLabeledReference c μ) (ambientLabeledPrior c ν) t)
      (innerSL ℝ (labeledAmbientRelativeGradient c
        (fun i => nativeDensityRatio μ (ν i) t) (fun i => nativeRatioGradient μ (ν i) t) t z)) z := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  let e := physicalBlockSplit r m
  let p := e z
  let f := fun i => nativeDensityRatio μ (ν i) t
  let u := fun i => nativeRatioGradient μ (ν i) t
  let F := fun p : Euc r × Euc m => denseJointRatio c f t p.1 p.2
  let A := denseJointLabelRelativeGradient c f t p.1 p.2
  let B := denseJointPayloadRelativeGradient c u t p.1 p.2
  have hf (i : I) : HasFDerivAt (f i) (innerSL ℝ (u i p.2)) p.2 :=
    nativeDensityRatio_hasFDerivAt μ (ν i) hM (hN i) ht p.2
  have hF : DifferentiableAt ℝ F p := by
    unfold F denseJointRatio
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.mul
    · exact ((denseLabelWeight_hasFDerivAt c ht i p.1).comp p hasFDerivAt_fst).differentiableAt
    · exact ((hf i).comp p hasFDerivAt_snd).differentiableAt
  have H := split_joint_derivative hF
    (denseJointRatio_label_hasFDerivAt c f ht p.1 p.2)
    (denseJointRatio_payload_hasFDerivAt c f u t p.1 p.2 hf)
  have H' := H.comp z e.toContinuousLinearMap.hasFDerivAt
  have hEq : nativeDensityRatio (ambientLabeledReference c μ) (ambientLabeledPrior c ν) t=F ∘ e :=
    funext (ambient_labeled_nativeRatio c ν hν μ ht)
  rw [hEq]
  convert H' using 1
  · funext v
    rfl
  · ext v : 1
    let E := physicalBlockSplitIsometry r m
    change ⟪E.symm (WithLp.toLp 2 (A,B)),v⟫=⟪A,(e v).1⟫+⟪B,(e v).2⟫
    rw [← E.inner_map_map,E.apply_symm_apply,WithLp.prod_inner_apply]
    rfl

end
end DiffusionLower.Revision20261203
