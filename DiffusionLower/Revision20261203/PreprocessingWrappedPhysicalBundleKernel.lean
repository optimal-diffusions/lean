import DiffusionLower.Revision20261203.PreprocessingWrappedBundleProduct

/-! Measurability of the genuine periodized payload family and
conditional Gaussian-gated observation kernels. Arbitrary retained
book laws can be placed on the parameter space of those kernels. -/

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2400000
variable {r m n : ℕ}

theorem wrapped_periodicPayload_measurable (ell v : ℝ) :
    Measurable (fun U : Fin n → Euc m => periodicPayload U ell v) := by
  rw [Measure.measurable_measure]
  intro s hs
  simp only [periodicPayload,rawPeriodicPayload,Measure.smul_apply,smul_eq_mul,
    Measure.sum_apply _ hs,empiricalWrappedKernel]
  have hB (k : Fin n × (Fin m → ℤ)) :
      Measurable (fun U : Fin n → Euc m => U k.1 + latticeShift ell k.2) :=
    (measurable_pi_apply k.1).add measurable_const
  have hW : Measurable (gaussianKernel m v) := by unfold gaussianKernel; fun_prop
  have hD : Measurable (fun x : Euc m => Measure.dirac x s) :=
    (Measure.measurable_coe hs).comp Measure.measurable_dirac
  apply Measurable.mul
  · apply Measurable.inv
    apply Measurable.tsum
    intro k
    have H : Measurable (fun U : Fin n → Euc m => ENNReal.ofReal
        (gaussianKernel m v (U k.1+latticeShift ell k.2-0))) :=
      (hW.comp ((hB k).sub measurable_const)).ennreal_ofReal
    exact measurable_const.mul H
  · refine Measurable.tsum (fun k => (measurable_const.mul ?_).mul (hD.comp (hB k)))
    exact (hW.comp (hB k)).ennreal_ofReal

private theorem wrapped_measure_product_measurable {P X Y : Type*}
    [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
    (L : P → Measure X) (R : P → Measure Y)
    [∀ p, IsFiniteMeasure (L p)] [∀ p, IsFiniteMeasure (R p)]
    (hL : Measurable L) (hR : Measurable R) :
    Measurable (fun p => (L p).prod (R p)) := by
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod
  · rintro _ ⟨s,hs,t,ht,rfl⟩
    simp_rw [Measure.prod_prod]
    exact ((Measure.measurable_coe hs).comp hL).mul ((Measure.measurable_coe ht).comp hR)
  · simp_rw [← univ_prod_univ,Measure.prod_prod]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hL).mul
      ((Measure.measurable_coe MeasurableSet.univ).comp hR)

private theorem wrapped_gate_density_finite {P Y : Type*}
    [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (d : P → Y → ℝ≥0∞) (hd : ∀ p y, d p y≤1) (p : P) :
    IsFiniteMeasure (μ.withDensity (d p)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono (hd p)).trans_lt ?_
  simpa only [lintegral_const,one_mul] using measure_lt_top μ Set.univ⟩

theorem wrapped_gated_label_payload_measurable {P : Type*} [MeasurableSpace P]
    (center : Euc r) (A : P → Euc r → ℝ)
    (hA : Measurable A.uncurry) (hA' : ∀ p y, A p y ∈ Icc 0 1)
    (cloud : P → Measure (Euc m)) [∀ p, IsProbabilityMeasure (cloud p)]
    (hC : Measurable cloud) (base : Measure (Euc m)) [IsProbabilityMeasure base] :
    Measurable (fun p => wrappedGatedLabelPayload center (A p) (cloud p) base) := by
  let μ := physicalShiftGaussian 1 center
  let _ : IsProbabilityMeasure μ := physicalShiftGaussian_probability (by norm_num) center
  let L := fun p y => ENNReal.ofReal (A p y/2)
  let R := fun p y => ENNReal.ofReal (1-A p y/2)
  let _ (p : P) := wrapped_gate_density_finite μ L
    (fun p y => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [(hA' p y).2])) p
  let _ (p : P) := wrapped_gate_density_finite μ R
    (fun p y => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [(hA' p y).1])) p
  have hL : Measurable (fun p => μ.withDensity (L p)) :=
    measurable_withDensity ((hA.div_const 2).ennreal_ofReal)
  have hR : Measurable (fun p => μ.withDensity (R p)) :=
    measurable_withDensity (((hA.div_const 2).const_sub 1).ennreal_ofReal)
  exact (wrapped_measure_product_measurable _ cloud hL hC).add
    (wrapped_measure_product_measurable _ (fun _ => base) hR measurable_const)

theorem wrapped_physical_row_measure_measurable {P : Type*} [MeasurableSpace P]
    (kind : TrainingKind) (δ : ℝ) (center : Euc r) (A : P → Euc r → ℝ)
    (hA : Measurable A.uncurry) (hA' : ∀ p y, A p y ∈ Icc 0 1)
    (cloud : P → Measure (Euc m)) [∀ p, IsProbabilityMeasure (cloud p)]
    (hC : Measurable cloud) (base : Measure (Euc m)) [IsProbabilityMeasure base] :
    Measurable (fun p => diffusionObservation kind δ
      ((wrappedGatedLabelPayload center (A p) (cloud p) base).map (physicalBlockSplit r m).symm)) := by
  let L := fun p => (wrappedGatedLabelPayload center (A p) (cloud p) base).map (physicalBlockSplit r m).symm
  have hL : Measurable L := (Measure.measurable_map _
    (physicalBlockSplit r m).symm.continuous.measurable).comp
      (wrapped_gated_label_payload_measurable center A hA hA' cloud hC base)
  let _ (p : P) : IsProbabilityMeasure (L p) := by
    have hAm : Measurable (A p) := hA.comp measurable_prodMk_left
    let _ := wrappedGatedLabelPayload_probability center _ hAm (hA' p) (cloud p) base
    exact (Measure.isProbabilityMeasure_map_iff
      (physicalBlockSplit r m).symm.continuous.measurable.aemeasurable).2 inferInstance
  cases kind
  · exact hL
  · exact (Measure.measurable_map _ (by fun_prop :
      Measurable (fun p : Euc (r+m) × Euc (r+m) => p.1+Real.sqrt δ • p.2))).comp
      (wrapped_measure_product_measurable L (fun _ => stdGaussian (Euc (r+m))) hL measurable_const)

theorem wrapped_physical_row_measure_probability {P : Type*} [MeasurableSpace P]
    (kind : TrainingKind) (δ : ℝ) (center : Euc r) (A : P → Euc r → ℝ)
    (hA : Measurable A.uncurry) (hA' : ∀ p y, A p y ∈ Icc 0 1)
    (cloud : P → Measure (Euc m)) [∀ p, IsProbabilityMeasure (cloud p)]
    (base : Measure (Euc m)) [IsProbabilityMeasure base] (p : P) :
    IsProbabilityMeasure (diffusionObservation kind δ
      ((wrappedGatedLabelPayload center (A p) (cloud p) base).map (physicalBlockSplit r m).symm)) := by
  have hAm : Measurable (A p) := hA.comp measurable_prodMk_left
  let _ := wrappedGatedLabelPayload_probability center _ hAm (hA' p) (cloud p) base
  let _ := (Measure.isProbabilityMeasure_map_iff
    (physicalBlockSplit r m).symm.continuous.measurable.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (wrappedGatedLabelPayload center (A p) (cloud p) base))
  infer_instance

/-- The actual conditional law of all prospective rows of one book. -/
def wrappedPhysicalBookRowsKernel {P J : Type*} [MeasurableSpace P] [Fintype J]
    (kind : J → TrainingKind) (δ : J → ℝ) (center : Euc r) (A : P → Euc r → ℝ)
    (hA : Measurable A.uncurry) (hA' : ∀ p y, A p y ∈ Icc 0 1)
    (cloud : P → Measure (Euc m)) [∀ p, IsProbabilityMeasure (cloud p)]
    (hC : Measurable cloud) (base : Measure (Euc m)) [IsProbabilityMeasure base] :
    Kernel P (J → Euc (r+m)) where
  toFun p := Measure.pi (fun k => diffusionObservation (kind k) (δ k)
    ((wrappedGatedLabelPayload center (A p) (cloud p) base).map (physicalBlockSplit r m).symm))
  measurable' := by
    let ν := fun k p => diffusionObservation (kind k) (δ k)
      ((wrappedGatedLabelPayload center (A p) (cloud p) base).map (physicalBlockSplit r m).symm)
    let _ (k : J) (p : P) : IsProbabilityMeasure (ν k p) :=
      wrapped_physical_row_measure_probability (kind k) (δ k) center A hA hA' cloud base p
    let _ (p : P) : IsProbabilityMeasure (Measure.pi (fun k => ν k p)) := inferInstance
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨s,hs,rfl⟩
    change Measurable (fun p : P => (Measure.pi (fun k => ν k p)) (univ.pi s))
    simp_rw [Measure.pi_pi]
    have hSets (k : J) : MeasurableSet (s k) := hs k (mem_univ k)
    exact Finset.measurable_prod _ (fun k _ =>
      (Measure.measurable_coe (hSets k)).comp
        (wrapped_physical_row_measure_measurable (kind k) (δ k) center A hA hA' cloud hC base))

instance wrappedPhysicalBookRowsKernel_markov {P J : Type*} [MeasurableSpace P] [Fintype J]
    (kind : J → TrainingKind) (δ : J → ℝ) (center : Euc r) (A : P → Euc r → ℝ)
    (hA : Measurable A.uncurry) (hA' : ∀ p y, A p y ∈ Icc 0 1)
    (cloud : P → Measure (Euc m)) [∀ p, IsProbabilityMeasure (cloud p)]
    (hC : Measurable cloud) (base : Measure (Euc m)) [IsProbabilityMeasure base] :
    IsMarkovKernel (wrappedPhysicalBookRowsKernel kind δ center A hA hA' cloud hC base) := by
  constructor
  intro p
  let _ (k : J) := wrapped_physical_row_measure_probability (kind k) (δ k) center A hA hA' cloud base p
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun k => diffusionObservation (kind k) (δ k)
    ((wrappedGatedLabelPayload center (A p) (cloud p) base).map (physicalBlockSplit r m).symm))))

end
end DiffusionLower.Revision20261203
