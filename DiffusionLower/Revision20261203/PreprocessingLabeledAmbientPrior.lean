import DiffusionLower.Revision20261203.PreprocessingPhysicalBlocks
import DiffusionLower.Revision20261203.PreprocessingLabeledMixtureScore

/-! Actual labeled prior in the original ambient Euclidean space, and
its native reference density ratio at every positive physical time. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal RealInnerProductSpace BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

def ambientLabeledPrior (c : I → Euc r) (ν : I → Measure (Euc m)) :
    Measure (Euc (r+m)) :=
  ∑ j : I, (Fintype.card I:ℝ≥0∞)⁻¹ •
    ((Measure.dirac (c j)).prod (ν j)).map (physicalBlockSplit r m).symm

theorem ambientLabeledPrior_probability (c : I → Euc r) (ν : I → Measure (Euc m))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) :
    IsProbabilityMeasure (ambientLabeledPrior c ν) := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  have hP (i : I) : IsProbabilityMeasure (((Measure.dirac (c i)).prod (ν i)).map
      (physicalBlockSplit r m).symm) :=
    (Measure.isProbabilityMeasure_map_iff
      (physicalBlockSplit r m).symm.continuous.measurable.aemeasurable).2 inferInstance
  constructor
  unfold ambientLabeledPrior
  simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  have hN : (Fintype.card I:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne'
  simp only [fun i => (hP i).measure_univ,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _)]

theorem ambientLabeledPrior_density (c : I → Euc r) (ν : I → Measure (Euc m))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) {t : ℝ} (ht : 0 < t)
    (z : Euc (r+m)) :
    smoothedDensity (ambientLabeledPrior c ν) t z =
      (Fintype.card I:ℝ)⁻¹ * ∑ i, gaussianKernel r t ((physicalBlockSplit r m z).1-c i) *
        smoothedDensity (ν i) t (physicalBlockSplit r m z).2 := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  let P := fun i : I => ((Measure.dirac (c i)).prod (ν i)).map (physicalBlockSplit r m).symm
  let w := (Fintype.card I:ℝ≥0∞)⁻¹
  have hP (i : I) : IsProbabilityMeasure (P i) :=
    (Measure.isProbabilityMeasure_map_iff
      (physicalBlockSplit r m).symm.continuous.measurable.aemeasurable).2 inferInstance
  have hw : w ≠ ∞ := ENNReal.inv_ne_top.mpr
    (by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne')
  let F := fun y : Euc (r+m) => gaussianKernel (r+m) t (z-y)
  change (∫ y, F y ∂(∑ i : I, w • P i))=_
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure,smul_eq_mul,← Finset.mul_sum,w,
      ENNReal.toReal_inv,ENNReal.toReal_natCast]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change smoothedDensity (P i) t z=_
    unfold P
    rw [physical_split_smoothed_refProd_density _ _ ht,smoothedDensity_dirac]
  · intro i _
    let _ := hP i
    exact (Dense.PhysicalChannel.integrable_gaussianKernel (P i) ht z).smul_measure hw

def ambientLabeledDensePrior (c : I → Euc r) (books : I → Dense.Revised.Book m M) (β : ℝ) :
    Measure (Euc (r+m)) :=
  ambientLabeledPrior c (fun i => Dense.Revised.prior (books i) β)

def ambientLabeledReference (c : I → Euc r) (μ : Measure (Euc m)) :
    Measure (Euc (r+m)) :=
  ((uniformPhysicalLabelPrior c).prod μ).map (physicalBlockSplit r m).symm

theorem ambientLabeledReference_probability (c : I → Euc r) (μ : Measure (Euc m))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (ambientLabeledReference c μ) := by
  let _ := uniformPhysicalLabelPrior_probability c
  exact (Measure.isProbabilityMeasure_map_iff
    (physicalBlockSplit r m).symm.continuous.measurable.aemeasurable).2 inferInstance

theorem ambient_labeled_nativeRatio (c : I → Euc r)
    (ν : I → Measure (Euc m)) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (μ : Measure (Euc m)) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) (z : Euc (r+m)) :
    nativeDensityRatio (ambientLabeledReference c μ) (ambientLabeledPrior c ν) t z =
      denseJointRatio c (fun i => nativeDensityRatio μ (ν i) t) t
        (physicalBlockSplit r m z).1 (physicalBlockSplit r m z).2 := by
  let _ := uniformPhysicalLabelPrior_probability c
  let p := physicalBlockSplit r m z
  let h := smoothedDensity (uniformPhysicalLabelPrior c) t p.1
  let g := smoothedDensity μ t p.2
  unfold nativeDensityRatio ambientLabeledReference
  rw [physical_split_smoothed_refProd_density _ _ ht,ambientLabeledPrior_density c ν hν ht]
  unfold denseJointRatio
  change _ / (h*g)=_
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [denseLabelWeight_eq_nativeRatio c ht i p.1,nativeDensityRatio,smoothedDensity_dirac]
  change _ = (Fintype.card I:ℝ)⁻¹*(gaussianKernel r t (p.1-c i)/h) *
    (smoothedDensity (ν i) t p.2/g)
  ring

end
end DiffusionLower.Revision20261203
