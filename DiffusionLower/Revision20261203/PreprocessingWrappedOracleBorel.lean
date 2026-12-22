import DiffusionLower.Revision20261203.PreprocessingWrappedBookLaw

/-! Real, all-positive-query Borel score oracle on the actual private
integer-size books, including every causally exposed mask. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 4700000
variable {r m k : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]

def wrappedNativeAmbientPriorKernel {P : Type*} [MeasurableSpace P]
    (c : I → Euc r) (A : P → I → Euc r → ℝ) (hA : ∀ i, Measurable (fun p : P × Euc r => A p.1 i p.2))
    (hB : ∀ p i y,A p i y∈Icc 0 1)
    (cloud : P → I → Measure (Euc m)) (hc : ∀ p i, IsProbabilityMeasure (cloud p i))
    (hC : ∀ i, Measurable (fun p => cloud p i))
    (base : Measure (Euc m)) [IsProbabilityMeasure base] : Kernel P (Euc (r+m)) where
  toFun p := wrappedGatedAmbientPrior c (A p) (cloud p) base
  measurable' := by
    let row := fun i (p : P) =>
      (wrappedGatedLabelPayload (c i) (A p i) (cloud p i) base).map (physicalBlockSplit r m).symm
    have hRow (i : I) : Measurable (row i) := by
      let _ (p : P) : IsProbabilityMeasure (cloud p i) := hc p i
      exact (Measure.measurable_map _ (physicalBlockSplit r m).symm.continuous.measurable).comp
        (wrapped_gated_label_payload_measurable (c i) (fun p => A p i) (hA i)
          (fun p y => hB p i y) (fun p => cloud p i) (hC i) base)
    apply Measure.measurable_of_measurable_coe
    intro E hE
    unfold wrappedGatedAmbientPrior
    simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul ((Measure.measurable_coe hE).comp (hRow i)))

instance wrappedNativeAmbientPriorKernel_markov {P : Type*} [MeasurableSpace P]
    (c : I → Euc r) (A : P → I → Euc r → ℝ) (hA : ∀ i, Measurable (fun p : P × Euc r => A p.1 i p.2))
    (hB : ∀ p i y,A p i y∈Icc 0 1)
    (cloud : P → I → Measure (Euc m)) (hc : ∀ p i, IsProbabilityMeasure (cloud p i))
    (hC : ∀ i, Measurable (fun p => cloud p i)) (base : Measure (Euc m)) [IsProbabilityMeasure base] :
    IsMarkovKernel (wrappedNativeAmbientPriorKernel c A hA hB cloud hc hC base) := by
  constructor
  intro p
  exact wrappedGatedAmbientPrior_probability c (A p) (fun i => (hA i).comp measurable_prodMk_left)
    (hB p) (cloud p) (hc p) base

abbrev WrappedPhysicalQuery (r m : ℕ) := Ioi (0:ℝ) × Euc (r+m)

def wrappedPrivateBookOracle (c : I → Euc r) (n : Fin k → ℕ) (ell v T eps : ℝ)
    (seen : Finset I) (p : I → WrappedPrivateBook m n) (q : WrappedPhysicalQuery r m) : Euc (r+m) :=
  let base := physicalShiftGaussian v (0:Euc m)
  let ref := wrappedGatedAmbientPrior c (fun _ _ => 0) (fun _ => base) base
  let A := wrappedActualManuscriptGate c (fun i => (p i).2.1)
  wrappedClippedOracle (exactScore ref) c A (fun i => n (p i).1)
    (fun i => (p i).2.2) ell v T eps seen q.1.1 q.2

theorem wrappedPrivateBookOracle_borel (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ j,0<n j)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (T eps : ℝ) (seen : Finset I) :
    Measurable (fun p : (I → WrappedPrivateBook m n) × WrappedPhysicalQuery r m =>
      wrappedPrivateBookOracle c n ell v T eps seen p.1 p.2) := by
  let P := I → WrappedPrivateBook m n
  let B := (P × Ioi (0:ℝ)) × Euc (r+m)
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  let ref := wrappedGatedAmbientPrior c (fun _ _ => 0) (fun _ => base) base
  let _ : IsProbabilityMeasure ref := wrappedGatedAmbientPrior_probability c (fun _ _ => 0)
    (fun _ => measurable_const) (fun _ _ => by norm_num) (fun _ => base) (fun _ => inferInstance) base
  let A := fun (p : P) => wrappedActualManuscriptGate c (fun j => (p j).2.1)
  let cloud := fun (p : P) (j : I) => periodicPayload (wrappedPhaseCloud (p j).2.2) ell v
  have hC (i : I) : Measurable (fun p : P => cloud p i) :=
    (wrappedPrivateCloud_measurable n ell v).comp (measurable_pi_apply i)
  have hP (p : P) (i : I) : IsProbabilityMeasure (cloud p i) :=
    wrapped_cloud_probability hl hv (hn (p i).1) (p i).2.2
  have hA (i : I) : Measurable (fun p : P × Euc r => A p.1 i p.2) := by
    apply wrappedCloudActivation_properties.1.comp
    have hT := (wrappedPrivateThreshold_measurable (m:=m) n).comp
      ((measurable_pi_apply i).comp (measurable_fst : Measurable (fun p : P × Euc r => p.1)))
    exact hT.sub ((gaussianHardMaximum_continuous _ _).measurable.comp measurable_snd)
  have hB (p : P) (i : I) (y : Euc r) : A p i y∈Icc 0 1 := wrappedCloudActivation_properties.2.2.2.1 _
  let A' := fun (i : I) (p : P) => wrappedSingleLabelGate (A p) i
  have hA' (i j : I) : Measurable (fun p : P × Euc r => A' i p.1 j p.2) := by
    by_cases H : j=i
    · simpa only [A',wrappedSingleLabelGate,H,ite_true] using hA j
    · simpa only [A',wrappedSingleLabelGate,H,ite_false] using
        (measurable_const : Measurable (fun _ : P × Euc r => (0:ℝ)))
  have hB' (i : I) (p : P) (j : I) (y : Euc r) : A' i p j y∈Icc 0 1 := by
    by_cases H : j=i <;> simp [A',wrappedSingleLabelGate,H,hB]
  let κ (i : I) := wrappedNativeAmbientPriorKernel c (A' i) (hA' i) (hB' i) cloud hP hC base
  let _ (i : I) : IsMarkovKernel (κ i) := wrappedNativeAmbientPriorKernel_markov .. 
  have hR : Measurable (fun p : B => exactScore ref p.1.2.1 p.2) :=
    wrapped_kernel_actual_score_joint_borel (Kernel.const P ref)
  let L := fun p : P × WrappedPhysicalQuery r m => ((p.1,p.2.1),p.2.2)
  have hL : Measurable L := by unfold L WrappedPhysicalQuery; fun_prop
  have hPub : Measurable (fun p : P × WrappedPhysicalQuery r m => exactScore ref p.2.1.1 p.2.2) := hR.comp hL
  have hRef (p : P) :
      wrappedGatedAmbientPrior c (fun _ _ => 0) (cloud p) base=ref := by
    unfold ref wrappedGatedAmbientPrior
    apply Finset.sum_congr rfl
    intro i _
    simp [wrappedGatedLabelPayload]
  have hCorr (i : I) : Measurable (fun p : P × WrappedPhysicalQuery r m =>
      wrappedSingleLabelCorrection c (A p.1) (fun j => n (p.1 j).1) (fun j => (p.1 j).2.2)
        ell v p.2.1.1 p.2.2 i) := by
    have H (p : P × WrappedPhysicalQuery r m) :
        wrappedSingleLabelCorrection c (A p.1) (fun j => n (p.1 j).1) (fun j => (p.1 j).2.2)
          ell v p.2.1.1 p.2.2 i = exactScore (κ i p.1) p.2.1.1 p.2.2 - exactScore ref p.2.1.1 p.2.2 := by
      rw [wrapped_single_label_actual_correction c (A p.1)
        (fun j => (hA j).comp measurable_prodMk_left) (hB p.1)
        (fun j => n (p.1 j).1) (fun j => hn (p.1 j).1) (fun j => (p.1 j).2.2) hl hv p.2.1.2 p.2.2 i]
      change _-exactScore (wrappedGatedAmbientPrior c (fun _ _ => 0) (cloud p.1) base) _ _=_
      rw [hRef p.1]
      rfl
    simp_rw [H]
    exact ((wrapped_kernel_actual_score_joint_borel (κ i)).comp hL).sub hPub
  let tm := fun p : P × WrappedPhysicalQuery r m => p.2.1.1
  have htm : Measurable tm := by unfold tm WrappedPhysicalQuery; fun_prop
  let qx := fun p : P × WrappedPhysicalQuery r m => p.2.2
  have hqx : Measurable qx := measurable_snd.comp measurable_snd
  have hW (i : I) : Measurable (fun p : P × WrappedPhysicalQuery r m =>
      wrappedPublicLabelPosterior c (physicalBlockSplit r m (qx p)).1 (tm p) i) := by
    unfold wrappedPublicLabelPosterior
    have H (j : I) : Measurable (fun p : P × WrappedPhysicalQuery r m =>
        gaussianKernel r (1+tm p) ((physicalBlockSplit r m (qx p)).1-c j)) := by
      unfold gaussianKernel
      fun_prop
    exact (H i).div (Finset.measurable_sum _ (fun j _ => H j))
  change Measurable (fun p : P × WrappedPhysicalQuery r m =>
    wrappedClippedOracle (exactScore ref) c (A p.1) (fun j => n (p.1 j).1)
      (fun j => (p.1 j).2.2) ell v T eps seen (tm p) (qx p))
  unfold wrappedClippedOracle
  apply hPub.add
  refine ((Dense.contDiff_cutoff.continuous.measurable.comp (htm.const_mul 2)).mul
      (Dense.contDiff_cutoff.continuous.measurable.comp ((htm.div_const T).const_sub 3))).smul ?_
  apply Finset.measurable_sum
  intro i _
  apply (Dense.contDiff_cutoff.continuous.measurable.comp ((hW i).const_mul 12 |>.sub_const 7)).smul
  unfold wrappedScoreClip wrappedScoreClipGate
  exact (Dense.contDiff_cutoff.continuous.measurable.comp
    (((htm.mul ((hCorr i).norm.pow_const 2)).div_const (eps^2)).const_mul 16 |>.add_const 2 |>.div_const 3)).smul
      (hCorr i)

end
end DiffusionLower.Revision20261203
