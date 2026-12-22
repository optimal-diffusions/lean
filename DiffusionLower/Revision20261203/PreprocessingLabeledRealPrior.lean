import DiffusionLower.Revision20261203.PreprocessingLabeledOracle
import DiffusionLower.Revision20261203.PreprocessingRatioGradient
import DiffusionLower.Model.PointMass

/-! The exact finite Gaussian label mixture and its posterior
probabilities at physical time t. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}

def uniformPhysicalLabelPrior (c : I → Euc r) : Measure (Euc r) :=
  ∑ j : I, (Fintype.card I:ℝ≥0∞)⁻¹ • Measure.dirac (c j)

theorem uniformPhysicalLabelPrior_probability (c : I → Euc r) :
    IsProbabilityMeasure (uniformPhysicalLabelPrior c) := by
  constructor
  unfold uniformPhysicalLabelPrior
  simp only [Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne')
    (ENNReal.natCast_ne_top _)]

private theorem integral_uniformPhysicalLabelPrior (c : I → Euc r)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (f : Euc r → V) :
    (∫ y, f y ∂uniformPhysicalLabelPrior c) = (Fintype.card I:ℝ)⁻¹ • ∑ i, f (c i) := by
  unfold uniformPhysicalLabelPrior
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,
      Finset.smul_sum]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne'))

theorem uniformPhysicalLabelPrior_memLp (c : I → Euc r) :
    MemLp id 2 (uniformPhysicalLabelPrior c) := by
  let _ := uniformPhysicalLabelPrior_probability c
  let R := ∑ i, ‖c i‖
  apply MemLp.of_bound (p:=2) measurable_id.aestronglyMeasurable R
  apply ae_iff.mpr
  unfold uniformPhysicalLabelPrior
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hi : ‖c i‖ ≤ R := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  simp only [Measure.smul_apply,smul_eq_mul]
  have hE : MeasurableSet {a : Euc r | ¬ ‖id a‖ ≤ R} :=
    (measurableSet_le measurable_id.norm measurable_const).compl
  rw [Measure.dirac_apply' _ hE]
  rw [Set.indicator_of_notMem]
  · exact mul_zero _
  · exact fun hh => hh hi

theorem uniformPhysicalLabel_density (c : I → Euc r) (t : ℝ) (z : Euc r) :
    smoothedDensity (uniformPhysicalLabelPrior c) t z =
      (Fintype.card I:ℝ)⁻¹ * ∑ i, gaussianKernel r t (z-c i) := by
  exact integral_uniformPhysicalLabelPrior c (fun y => gaussianKernel r t (z-y))

theorem denseLabelWeight_eq_nativeRatio (c : I → Euc r) {t : ℝ} (ht : 0 < t)
    (j : I) (z : Euc r) :
    denseLabelWeight c t z j =
      (Fintype.card I:ℝ)⁻¹ * nativeDensityRatio (uniformPhysicalLabelPrior c) (Measure.dirac (c j)) t z := by
  let N : ℝ := Fintype.card I
  let a := fun i : I => Real.exp (-‖z-c i‖^2/(2*t))
  let b := (2*Real.pi*t)^(-(r:ℝ)/2)
  have hB : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hN : 0 < N := by
    unfold N
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty I›
  have ha : 0 < ∑ i, a i :=
    (Real.exp_pos _).trans_le (Finset.single_le_sum (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ j))
  unfold nativeDensityRatio
  rw [smoothedDensity_dirac,uniformPhysicalLabel_density]
  change a j/(∑ i, a i)=N⁻¹*((b*a j)/(N⁻¹*∑ i, b*a i))
  rw [← Finset.mul_sum]
  field_simp [ha.ne',hB.ne',hN.ne']

theorem uniformPhysicalLabel_posteriorMean (c : I → Euc r) {t : ℝ} (ht : 0 < t) (z : Euc r) :
    Dense.PhysicalChannel.posteriorMean (uniformPhysicalLabelPrior c) t z =
      ∑ i, denseLabelWeight c t z i • c i := by
  let _ := uniformPhysicalLabelPrior_probability c
  have hg := Dense.PhysicalChannel.smoothedDensity_pos (uniformPhysicalLabelPrior c) ht z
  rw [Dense.Revised.posteriorMean_eq_weighted_integral _ (uniformPhysicalLabelPrior_memLp c) ht z,
    integral_uniformPhysicalLabelPrior,Finset.smul_sum]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [denseLabelWeight_eq_nativeRatio c ht i z,nativeDensityRatio,smoothedDensity_dirac,smul_smul,smul_smul]
  congr 1
  ring

theorem actual_label_reference_score (c : I → Euc r) {t : ℝ} (ht : 0 < t) (z : Euc r) :
    exactScore (uniformPhysicalLabelPrior c) t z=denseLabelReferenceScore c t z := by
  let _ := uniformPhysicalLabelPrior_probability c
  rw [Dense.PhysicalChannel.exactScore_eq _ (uniformPhysicalLabelPrior_memLp c) ht,
    uniformPhysicalLabel_posteriorMean c ht]
  rfl

end
end DiffusionLower.Revision20261203
