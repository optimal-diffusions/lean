import DiffusionLower.Revision20261203.PreprocessingLabeledLowPointwise
import DiffusionLower.Revision20261203.PreprocessingLabeledCalibration
import DiffusionLower.Dense.RevisedJointSmooth
import DiffusionLower.Smoothness.SmoothClass

/-! The actual labeled joint oracle, with the manuscript's concrete
time and responsibility gates, is jointly smooth at positive time. -/

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

omit [Nonempty I] in
theorem contDiffAt_denseLabelWeight (c : I → Euc r) (i : I)
    (q : Query r) (hq : 0<q.1) :
    ContDiffAt ℝ ∞ (fun p : Query r => denseLabelWeight c p.1 p.2 i) q := by
  let F := fun i : I => fun p : Query r => Real.exp (-‖p.2-c i‖^2/(2*p.1))
  have hF (i : I) : ContDiffAt ℝ ∞ (F i) q := by
    unfold F
    have hNorm : ContDiffAt ℝ ∞ (fun p : Query r => ‖p.2-c i‖^2) q :=
      (contDiff_norm_sq ℝ).contDiffAt.comp q (contDiffAt_snd.sub contDiffAt_const)
    exact (hNorm.neg.div (contDiffAt_const.mul contDiffAt_fst)
      (mul_ne_zero (by norm_num) hq.ne')).exp
  have h0 : (∑ j, F j q)≠0 := by
    have hf : ∀ j, 0<F j q := fun _ => Real.exp_pos _
    exact ((hf i).trans_le (Finset.single_le_sum (fun j _ => (hf j).le) (Finset.mem_univ i))).ne'
  exact (hF i).div (ContDiffAt.sum (fun j _ => hF j)) h0

omit [Nonempty I] in
theorem contDiffAt_denseLabelReferenceScore (c : I → Euc r) (q : Query r) (hq : 0<q.1) :
    ContDiffAt ℝ ∞ (fun p : Query r => denseLabelReferenceScore c p.1 p.2) q := by
  unfold denseLabelReferenceScore
  exact (contDiffAt_fst.inv hq.ne').smul
    ((ContDiffAt.sum fun i _ => (contDiffAt_denseLabelWeight c i q hq).smul contDiffAt_const).sub
      contDiffAt_snd)

omit [Fintype I] [Nonempty I] in
theorem physical_score_join_eq_symm (a : Euc r) (b : Euc m) :
    physical_score_join a b=(physicalBlockSplit r m).symm (a,b) := by
  apply (physicalBlockSplit r m).injective
  rw [physical_split_score_join,(physicalBlockSplit r m).apply_symm_apply]

omit [Nonempty I] in
theorem actual_labeled_dense_smooth (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r)
    {T β : ℝ} (hT : 0<T) (hb : 0≤β) (hb' : β≤1/2) (K E : ℝ)
    (ψ ζ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hζ : ContDiff ℝ ∞ ζ) :
    IsSmoothField (r+m) (actualLabeledDenseField books c T β K E ψ ζ) := by
  intro q hq
  have hq0 : 0<q.1 := hq
  let e := physicalBlockSplit r m
  let p : Query (r+m) → Euc r × Euc m := fun y => e y.2
  let z : Query (r+m) → Query r := fun y => (y.1,(p y).1)
  let zT : Query (r+m) → Query r := fun y => (T,(p y).1)
  let x : Query (r+m) → Query m := fun y => (y.1,(p y).2)
  have hp : ContDiffAt ℝ ∞ p q := e.contDiff.contDiffAt.comp q contDiffAt_snd
  have hz : ContDiffAt ℝ ∞ z q := contDiffAt_fst.prodMk hp.fst
  have hzT : ContDiffAt ℝ ∞ zT q := contDiffAt_const.prodMk hp.fst
  have hx : ContDiffAt ℝ ∞ x q := contDiffAt_fst.prodMk hp.snd
  let label := (fun v : Query r => denseLabelReferenceScore c v.1 v.2) ∘ z
  let ref := fun v : Query m => exactScore (Cloud.Revised.reference m) v.1 v.2
  have hLabel : ContDiffAt ℝ ∞ label q :=
    (contDiffAt_denseLabelReferenceScore c (z q) hq0).comp q hz
  have hRef₀ : ContDiffAt ℝ ∞ ref (x q) := by
    have hq' : 0<(x q).1 := hq0
    have hh := SquareRoot.Revised.contDiffAt_referenceField (show 1≤m from hm) hq'
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_positiveTime m).mem_nhds hq'] with y hy
    exact (SquareRoot.Revised.referenceField_eq (show 1≤m from hm) hy y.2).symm
  let b := ref ∘ x
  have hB : ContDiffAt ℝ ∞ b q := hRef₀.comp q hx
  let U := fun (i : I) (v : Query m) => Dense.Revised.oracle (books i) β K E v.1 v.2
  have hU₀ (i : I) : ContDiffAt ℝ ∞ (U i) (x q) :=
    ((Dense.Revised.contDiffOn_oracle hm hM (books i) K E hb hb') (x q) hq0).contDiffAt
      ((isOpen_positiveTime m).mem_nhds hq0)
  let W := fun (i : I) (v : Query r) => denseLabelWeight c v.1 v.2 i
  have hW (i : I) : ContDiffAt ℝ ∞ (W i) (zT q) := contDiffAt_denseLabelWeight c i (zT q) hT
  let V := fun (i : I) => (ψ ∘ W i ∘ zT)
  have hV (i : I) : ContDiffAt ℝ ∞ (V i) q := hψ.contDiffAt.comp q ((hW i).comp q hzT)
  let F := fun i v => V i v • (U i (x v)-b v)
  have hF (i : I) : ContDiffAt ℝ ∞ (F i) q :=
    (hV i).smul (((hU₀ i).comp q hx).sub hB)
  let Pay := fun v : Query (r+m) => b v+ζ v.1 • ∑ i, F i v
  have hPay : ContDiffAt ℝ ∞ Pay q := hB.add
    ((hζ.contDiffAt.comp q contDiffAt_fst).smul (ContDiffAt.sum (fun i _ => hF i)))
  apply ContDiffAt.contDiffWithinAt
  have hOut : (fun v : Query (r+m) => actualLabeledDenseField books c T β K E ψ ζ v.1 v.2) =
      fun v => e.symm (label v,Pay v) := by
    funext v
    unfold actualLabeledDenseField
    simpa only [label,Pay,F,V,W,zT,b,ref,x,z,p,e,U,Function.comp_apply,actualLabeledDenseApprox] using
      physical_score_join_eq_symm (label v) (Pay v)
  rw [hOut]
  exact e.symm.contDiff.contDiffAt.comp q (hLabel.prodMk hPay)

end
end DiffusionLower.Revision20261203
