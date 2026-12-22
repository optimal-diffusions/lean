import DiffusionLower.Revision20261203.PreprocessingLabeledLowPointwise
import DiffusionLower.Revision20261203.PreprocessingLabeledActualScore

/-! A genuine Borel version of the actual gate field on the complete
query space, with the required original values at every positive time.
The arbitrary non-positive extension is not a legal query. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1700000

variable {I : Type*} [Fintype I] {r m M : ℕ}

def physicalReferenceScoreBorel (μ : Measure (Euc m)) (q : Query m) : Euc m :=
  q.1⁻¹ • (Dense.PhysicalChannel.posteriorMean μ q.1 q.2-q.2)

theorem physicalReferenceScoreBorel_measurable (μ : Measure (Euc m))
    [IsProbabilityMeasure μ] : Measurable (physicalReferenceScoreBorel μ) := by
  let p : Query m → Euc m := fun q => Dense.PhysicalChannel.posteriorMean μ q.1 q.2
  have hp : Measurable p := Dense.PhysicalChannel.measurable_posteriorMean μ
  exact measurable_fst.inv.smul (hp.sub measurable_snd)

def actualLabeledDenseBorel (books : I → Dense.Revised.Book m M)
    (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ) (q : Query (r+m)) : Euc (r+m) :=
  let p := physicalBlockSplit r m q.2
  let b := physicalReferenceScoreBorel (Cloud.Revised.reference m) (q.1,p.2)
  physical_score_join (denseLabelReferenceScore c q.1 p.1)
    (b+ζ q.1 • ∑ i, ψ (denseLabelWeight c T p.1 i) • (Dense.Revised.oracle (books i) β K E q.1 p.2-b))

theorem actualLabeledDenseBorel_eq_at (hm : 0<m) (books : I → Dense.Revised.Book m M)
    (c : I → Euc r) (T β K E : ℝ) (ψ ζ : ℝ → ℝ) {t : ℝ} (ht : 0<t) (y : Euc (r+m)) :
    actualLabeledDenseBorel books c T β K E ψ ζ (t,y) =
      actualLabeledDenseField books c T β K E ψ ζ t y := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let p := physicalBlockSplit r m y
  let f := fun b : Euc m => physical_score_join (denseLabelReferenceScore c t p.1)
    (b+ζ t • ∑ i, ψ (denseLabelWeight c T p.1 i) • (Dense.Revised.oracle (books i) β K E t p.2-b))
  have h := Dense.PhysicalChannel.exactScore_eq (Cloud.Revised.reference m)
    (Cloud.Revised.memLp_reference hm) ht p.2
  exact congrArg f h.symm

theorem denseLabelWeight_joint_measurable (c : I → Euc r) (i : I) :
    Measurable (fun q : Query r => denseLabelWeight c q.1 q.2 i) := by
  unfold denseLabelWeight
  let A := fun i : I => fun q : Query r => Real.exp (-‖q.2-c i‖^2/(2*q.1))
  have hA (i : I) : Measurable (A i) := by unfold A; fun_prop
  exact (hA i).div (Finset.measurable_sum _ (fun j _ => hA j))

theorem denseLabelReferenceScore_joint_measurable (c : I → Euc r) :
    Measurable (fun q : Query r => denseLabelReferenceScore c q.1 q.2) := by
  unfold denseLabelReferenceScore
  exact measurable_fst.inv.smul
    ((Finset.measurable_sum _ (fun i _ => (denseLabelWeight_joint_measurable c i).smul_const _)).sub
      measurable_snd)

theorem actualLabeledDenseBorel_measurable (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) (T : ℝ)
    {β : ℝ} (hb : 0≤β) (hb' : β≤1/2) (K E : ℝ) (ψ ζ : ℝ → ℝ)
    (hψ : Measurable ψ) (hζ : Measurable ζ) :
    Measurable (actualLabeledDenseBorel books c T β K E ψ ζ) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let z : Query (r+m) → Euc r := fun q => (physicalBlockSplit r m q.2).1
  let x : Query (r+m) → Euc m := fun q => (physicalBlockSplit r m q.2).2
  let qZ : Query (r+m) → Query r := fun q => (q.1,z q)
  let qT : Query (r+m) → Query r := fun q => (T,z q)
  let qX : Query (r+m) → Query m := fun q => (q.1,x q)
  let b := physicalReferenceScoreBorel (Cloud.Revised.reference m) ∘ qX
  have hz : Measurable z := measurable_fst.comp ((physicalBlockSplit r m).continuous.measurable.comp measurable_snd)
  have hx : Measurable x := measurable_snd.comp ((physicalBlockSplit r m).continuous.measurable.comp measurable_snd)
  have hqZ : Measurable qZ := measurable_fst.prodMk hz
  have hqT : Measurable qT := measurable_const.prodMk hz
  have hqX : Measurable qX := measurable_fst.prodMk hx
  have hB : Measurable b := (physicalReferenceScoreBorel_measurable _).comp hqX
  let W := fun i : I => fun q : Query r => denseLabelWeight c q.1 q.2 i
  have hW (i : I) : Measurable (W i) := denseLabelWeight_joint_measurable c i
  let Phi := fun i : I => (ψ ∘ (W i)) ∘ qT
  have hPhi (i : I) : Measurable (Phi i) := (hψ.comp (hW i)).comp hqT
  let e : I → Query (r+m) → Dense.Revised.Book m M × Query m := fun i q => (books i,qX q)
  let u₀ := fun p : Dense.Revised.Book m M × Query m => Dense.Revised.oracle p.1 β K E p.2.1 p.2.2
  have hu₀ : Measurable u₀ := Dense.Revised.measurable_oracle hm hM hb hb' K E
  let u : I → Query (r+m) → Euc m := fun i q => Dense.Revised.oracle (books i) β K E q.1 (x q)
  have he (i : I) : Measurable (e i) := measurable_const.prodMk hqX
  have hU (i : I) : Measurable (u i) := hu₀.comp (he i)
  let A := (fun q : Query r => denseLabelReferenceScore c q.1 q.2) ∘ qZ
  let S := fun q : Query (r+m) => ∑ i, Phi i q • (u i q-b q)
  let B := fun q : Query (r+m) => b q+ζ q.1 • S q
  have hA : Measurable A := (denseLabelReferenceScore_joint_measurable c).comp hqZ
  have htζ : Measurable (fun q : Query (r+m) => ζ q.1) := hζ.comp measurable_fst
  have hS : Measurable S := Finset.measurable_sum _ (fun i _ => (hPhi i).smul ((hU i).sub hB))
  have hB' : Measurable B := hB.add (htζ.smul hS)
  change Measurable (fun q => physical_score_join (A q) (B q))
  unfold physical_score_join
  exact (physicalBlockSplitIsometry r m).symm.continuous.measurable.comp
    ((MeasurableEquiv.toLp 2 _).measurable.comp (hA.prodMk hB'))

omit [Fintype I] in
theorem physical_score_join_affine (a : ℝ) (x : Euc r) (y z : Euc m) :
    physical_score_join x ((1-a) • y+a • z)=
      (1-a) • physical_score_join x y+a • physical_score_join x z := by
  unfold physical_score_join
  rw [← map_smul,← map_smul,← map_add]
  apply congrArg (physicalBlockSplitIsometry r m).symm
  apply WithLp.ofLp_injective 2
  change (x,(1-a) • y+a • z) = ((1-a) • x+a • x,(1-a) • y+a • z)
  rw [← add_smul,sub_add_cancel,one_smul]

end
end DiffusionLower.Revision20261203
