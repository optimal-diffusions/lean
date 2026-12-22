import DiffusionLower.Revision20261203.PreprocessingWrappedConvolution
import DiffusionLower.Cloud.RevisedRecognitionGaussian

/-! Recognition of a genuinely noised periodic payload. The individual
lattice translate is latent: the recorded event tests proximity to any
translate of any private phase. -/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {m n : ℕ}

def periodicPayloadRecognition (U : Fin n → Euc m) (ℓ R : ℝ) : Set (Euc m) :=
  ⋃ q : Fin n × (Fin m → ℤ), closedBall (U q.1+latticeShift ℓ q.2) R

theorem measurable_periodicPayloadRecognition (U : Fin n → Euc m) (ℓ R : ℝ) :
    MeasurableSet (periodicPayloadRecognition U ℓ R) :=
  MeasurableSet.iUnion (fun _ => isClosed_closedBall.measurableSet)

private def atomCenters (U : Fin n → Euc m) (ℓ : ℝ) : Set (Euc m) :=
  Set.range (fun q : Fin n × (Fin m → ℤ) => U q.1+latticeShift ℓ q.2)

private theorem atomCenters_measurable (U : Fin n → Euc m) (ℓ : ℝ) :
    MeasurableSet (atomCenters U ℓ) := Set.countable_range _ |>.measurableSet

private theorem periodicPayload_center_mass (U : Fin n → Euc m) (ℓ v : ℝ)
    (h0 : empiricalWrappedKernel U ℓ v 0 ≠ 0) (h1 : empiricalWrappedKernel U ℓ v 0 ≠ ∞) :
    periodicPayload U ℓ v (atomCenters U ℓ)=1 := by
  let V := atomCenters U ℓ
  have hV := atomCenters_measurable U ℓ
  unfold periodicPayload
  rw [Measure.smul_apply,smul_eq_mul]
  have hA : rawPeriodicPayload U ℓ v V=rawPeriodicPayload U ℓ v Set.univ := by
    unfold rawPeriodicPayload
    rw [Measure.sum_apply _ hV,Measure.sum_apply _ MeasurableSet.univ]
    apply tsum_congr
    intro q
    simp [Measure.smul_apply,Measure.dirac_apply' _ hV,show
      U q.1+latticeShift ℓ q.2∈atomCenters U ℓ from ⟨q,rfl⟩]
  rw [hA,rawPeriodicPayload_mass,ENNReal.inv_mul_cancel h0 h1]

theorem periodicPayload_true_recognition (U : Fin n → Euc m) (ℓ v R : ℝ)
    (h0 : empiricalWrappedKernel U ℓ v 0 ≠ 0) (h1 : empiricalWrappedKernel U ℓ v 0 ≠ ∞) :
    stdGaussian (Euc m) (closedBall 0 R) ≤
      smoothed (periodicPayload U ℓ v) 1 (periodicPayloadRecognition U ℓ R) := by
  let G := stdGaussian (Euc m)
  let P := periodicPayload U ℓ v
  let V := atomCenters U ℓ
  let S := periodicPayloadRecognition U ℓ R
  let _ := periodicPayload_probability U ℓ v h0 h1
  have hS := measurable_periodicPayloadRecognition U ℓ R
  have hV := atomCenters_measurable U ℓ
  have hV1 := periodicPayload_center_mass U ℓ v h0 h1
  have hMap : Measurable (fun p : Euc m × Euc m => p.1+Real.sqrt 1 • p.2) := by fun_prop
  unfold smoothed
  rw [Measure.map_apply hMap hS,Measure.prod_apply (hS.preimage hMap)]
  have hPoint (z : Euc m) (hz : z∈V) :
      G (closedBall 0 R) ≤ G (Prod.mk z ⁻¹'
        ((fun p : Euc m × Euc m => p.1+Real.sqrt 1 • p.2) ⁻¹' S)) := by
    apply measure_mono
    intro g hg
    obtain ⟨q,hq⟩ := hz
    change z+Real.sqrt 1 • g∈S
    rw [Real.sqrt_one,one_smul,← hq]
    apply mem_iUnion.2
    refine ⟨q,?_⟩
    change dist ((U q.1+latticeShift ℓ q.2)+g) (U q.1+latticeShift ℓ q.2)≤R
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hg
  calc
    _ = ∫⁻ z in V, G (closedBall 0 R) ∂P := by
      rw [setLIntegral_const,hV1,mul_one]
    _ ≤ ∫⁻ z in V, G (Prod.mk z ⁻¹'
        ((fun p : Euc m × Euc m => p.1+Real.sqrt 1 • p.2) ⁻¹' S)) ∂P :=
      lintegral_mono_ae ((ae_restrict_iff' hV).2 (Filter.Eventually.of_forall hPoint))
    _ ≤ _ := setLIntegral_le_lintegral _ _

end
end DiffusionLower.Revision20261203
