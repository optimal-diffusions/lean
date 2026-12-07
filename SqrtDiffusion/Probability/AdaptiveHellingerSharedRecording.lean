import SqrtDiffusion.Probability.AdaptiveHellingerInit
import SqrtDiffusion.Probability.RecordedPrefixNaturality

/-! Compare the endpoint stages of two programs with a common preceding recording
stage at every step. The recording contains the selected length and predictor
tape before the completion is sampled. All kernels are supplied as total
Markov kernels; no own-law-a.e. conditional versions enter the comparison. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace SqrtDiffusion

open Probability

section SharedCompProd

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace.CountableOrCountablyGenerated A B]

/-- The common first marginal is exactly the measure averaging the row losses,
including for singular completion kernels. -/
theorem squaredHellinger_compProd_shared_marginal (ρ : Measure A) [IsProbabilityMeasure ρ]
    (C D : Kernel A B) [IsMarkovKernel C] [IsMarkovKernel D] :
    squaredHellinger (ρ ⊗ₘ C) (ρ ⊗ₘ D) =
      ∫ a, squaredHellinger (C a) (D a) ∂ρ := by
  let g : A × B → ℝ := fun z ↦ Real.sqrt ((D.rnDeriv C z.1 z.2).toReal)
  have hg : sqrtDensity (ρ ⊗ₘ D) (ρ ⊗ₘ C) =ᵐ[ρ ⊗ₘ C] g := by
    filter_upwards [rnDeriv_measure_compProd_right ρ D C] with z hz
    simp only [g, sqrtDensity, hz]
  have hi : Integrable g (ρ ⊗ₘ C) :=
    ((memLp_sqrtDensity (ρ ⊗ₘ D) (ρ ⊗ₘ C)).integrable one_le_two).congr hg
  have hI : Integrable (fun a : A ↦ ∫ b, g (a,b) ∂C a) ρ := by
    exact hi.integral_compProd
  have hrow (a : A) : (∫ b, g (a,b) ∂C a) =
      ∫ b, sqrtDensity (D a) (C a) b ∂C a := by
    apply integral_congr_ae
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := D) (η := C) (a := a)] with b hb
    simp only [g, sqrtDensity, hb]
  calc
    _ = 2 - 2 * ∫ z, g z ∂(ρ ⊗ₘ C) := by
      rw [squaredHellinger_eq_two_sub_integral_sqrtDensity, integral_congr_ae hg]
    _ = 2 - 2 * ∫ a, ∫ b, g (a,b) ∂C a ∂ρ := by
      rw [Measure.integral_compProd hi]
    _ = ∫ a, (2 - 2 * ∫ b, g (a,b) ∂C a) ∂ρ := by
      rw [integral_sub (integrable_const 2) (hI.const_mul 2),
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a ↦ by
        change 2 - 2 * (∫ b, g (a,b) ∂C a) = squaredHellinger (C a) (D a)
        rw [hrow, squaredHellinger_eq_two_sub_integral_sqrtDensity]

end SharedCompProd

section SharedRecording

variable {T A B : Type*} [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]

/-- Local error of a whole recorded step, after first recording the same
selector/predictor draw in both experiments. -/
theorem squaredHellinger_compProd_shared_recording [MeasurableSpace.CountablyGenerated B]
    (S : Kernel T A) (C D : Kernel (T × A) B)
    [IsMarkovKernel S] [IsMarkovKernel C] [IsMarkovKernel D] (x : T) :
    squaredHellinger ((S ⊗ₖ C) x) ((S ⊗ₖ D) x) =
      ∫ a, squaredHellinger (C (x,a)) (D (x,a)) ∂S x := by
  have h := squaredHellinger_compProd_shared_marginal (S x) (C.sectR x) (D.sectR x)
  rw [squaredHellinger_eq_two_sub_integral_sqrtDensity] at h ⊢
  simpa only [Kernel.compProd_apply_eq_compProd_sectR, Kernel.sectR_apply] using h

/-- Projection of a grouped step retains exactly the prefix and the shared
selector/predictor record. -/
theorem map_compProd_shared_recording
    (P : Measure T) [IsFiniteMeasure P] (S : Kernel T A) (C : Kernel (T × A) B)
    [IsMarkovKernel S] [IsMarkovKernel C] :
    (P ⊗ₘ (S ⊗ₖ C)).map (fun p : T × (A × B) ↦ (p.1,p.2.1)) = P ⊗ₘ S := by
  change (P ⊗ₘ (S ⊗ₖ C)).map (Prod.fst ∘ MeasurableEquiv.prodAssoc.symm) = _
  rw [← Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable,
    Measure.compProd_assoc]
  exact Measure.fst_compProd _ _

end SharedRecording

section FiniteComparison

universe u
variable {H A B : Type u} [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace B]

abbrev SharedRecordingHistory (H A B : Type u) (n : ℕ) :=
  RecordedHistory H (A × B) n

variable (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (S : (i : ℕ) → Kernel (SharedRecordingHistory H A B i) A)
  (C D : (i : ℕ) → Kernel (SharedRecordingHistory H A B i × A) B)
  [∀ i, IsMarkovKernel (S i)] [∀ i, IsMarkovKernel (C i)] [∀ i, IsMarkovKernel (D i)]

/-- The full recorded law used in both experiments. The first law is formed
by supplying the exact completion kernel. -/
def sharedRecordingLaw (i : ℕ) : Measure (SharedRecordingHistory H A B i) :=
  finiteHistoryLaw (μ.map initialRecorded) (fun j ↦ S j ⊗ₖ C j) i

instance sharedRecordingLaw_isProbabilityMeasure (i : ℕ) :
    IsProbabilityMeasure (sharedRecordingLaw μ S C i) := by
  unfold sharedRecordingLaw
  infer_instance

/-- Retain the previous prefix and the actual pulled selector/predictor draw
from a complete record. The current exact endpoint is not part of this pair. -/
def recordedAugmentation (i n : ℕ) (hi : i < n) (x : SharedRecordingHistory H A B n) :
    SharedRecordingHistory H A B i × A :=
  let p := (recordedAppend i).symm (frestrictLe₂ (Nat.succ_le_of_lt hi) x)
  (p.1,p.2.1)

theorem measurable_recordedAugmentation (i n : ℕ) (hi : i < n) :
    Measurable (recordedAugmentation (H := H) (A := A) (B := B) i n hi) := by
  exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp
    ((recordedAppend i).symm.measurable.comp (measurable_frestrictLe₂ _))

/-- This is the exact law of the retained augmentation, with no conditioning
on visitation and no normalization of a restricted measure. -/
theorem sharedRecordingLaw_map_recordedAugmentation (i n : ℕ) (hi : i < n) :
    (sharedRecordingLaw μ S C n).map (recordedAugmentation i n hi) =
      sharedRecordingLaw μ S C i ⊗ₘ S i := by
  let π : SharedRecordingHistory H A B i × (A × B) → SharedRecordingHistory H A B i × A :=
    fun p ↦ (p.1,p.2.1)
  have hπ : Measurable π := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  change (sharedRecordingLaw μ S C n).map
    (π ∘ (recordedAppend i).symm ∘ frestrictLe₂ (Nat.succ_le_of_lt hi)) = _
  rw [← Measure.map_map hπ
    ((recordedAppend i).symm.measurable.comp (measurable_frestrictLe₂ _)),
    ← Measure.map_map (recordedAppend i).symm.measurable (measurable_frestrictLe₂ _)]
  unfold sharedRecordingLaw
  rw [finiteHistoryLaw_map_frestrictLe₂, finiteHistoryLaw_recorded_next]
  exact map_compProd_shared_recording _ _ _

def sharedRecordingLocalLoss (i : ℕ) (p : SharedRecordingHistory H A B i × A) : ℝ :=
  squaredHellinger (C i p) (D i p)

variable [MeasurableSpace.CountablyGenerated B]

private theorem sharedRecording_integral_localLoss (i n : ℕ) (hi : i < n) :
    (∫ x, sharedRecordingLocalLoss C D i (recordedAugmentation i n hi x)
      ∂sharedRecordingLaw μ S C n) =
      ∫ x, squaredHellinger ((S i ⊗ₖ C i) x) ((S i ⊗ₖ D i) x)
        ∂sharedRecordingLaw μ S C i := by
  let f := sharedRecordingLocalLoss C D i
  have hf : Measurable f := measurable_squaredHellinger_kernel (C i) (D i)
  have hiF : Integrable f (sharedRecordingLaw μ S C i ⊗ₘ S i) :=
    integrable_squaredHellinger_kernel _ (C i) (D i)
  calc
    _ = ∫ p, f p ∂((sharedRecordingLaw μ S C n).map (recordedAugmentation i n hi)) :=
      (integral_map (measurable_recordedAugmentation i n hi).aemeasurable
        hf.aestronglyMeasurable).symm
    _ = ∫ x, ∫ a, f (x,a) ∂S i x ∂sharedRecordingLaw μ S C i := by
      rw [sharedRecordingLaw_map_recordedAugmentation, Measure.integral_compProd hiF]
    _ = _ := by
      simp only [squaredHellinger_compProd_shared_recording, f, sharedRecordingLocalLoss]

variable [MeasurableSpace.CountablyGenerated H] [MeasurableSpace.CountablyGenerated A]

local instance recordedCarrier_countablyGenerated (n : ℕ) :
    MeasurableSpace.CountablyGenerated (RecordedCarrier H (A × B) n) := by
  cases n <;> dsimp [RecordedCarrier] <;> infer_instance

/-- Completion losses only, sampled on the first complete recorded law. -/
theorem squaredHellinger_sharedRecordingLaw_le (n : ℕ) :
    squaredHellinger (sharedRecordingLaw μ S C n) (sharedRecordingLaw ν S D n) ≤
      4 * squaredHellinger μ ν +
        4 * ∫ x, ∑ i : Fin n,
          sharedRecordingLocalLoss C D i (recordedAugmentation i n i.isLt x)
          ∂sharedRecordingLaw μ S C n := by
  have h := squaredHellinger_finiteHistoryLaw_le_of_different_initializers
    (μ.map (initialRecorded (H := H) (E := A × B))) (ν.map initialRecorded)
    (fun j ↦ S j ⊗ₖ C j) (fun j ↦ S j ⊗ₖ D j) n
  rw [squaredHellinger_map _ _ initialRecorded.measurableEmbedding, ← Fin.sum_univ_eq_sum_range] at h
  have hI (i : Fin n) : Integrable
      (fun x ↦ sharedRecordingLocalLoss C D i (recordedAugmentation i n i.isLt x))
      (sharedRecordingLaw μ S C n) := by
    have hm : Integrable (sharedRecordingLocalLoss C D i)
        ((sharedRecordingLaw μ S C n).map (recordedAugmentation i n i.isLt)) := by
      rw [sharedRecordingLaw_map_recordedAugmentation]
      exact integrable_squaredHellinger_kernel _ (C i) (D i)
    exact hm.comp_measurable (measurable_recordedAugmentation i n i.isLt)
  rw [integral_finsetSum _ (fun i _ ↦ hI i)]
  simp only [sharedRecording_integral_localLoss μ S C D]
  exact h

/-- Obey a supplied common absorbing/padding rule: the ordinary endpoint
loss is exactly zero at each inactive recorded step, including off support. -/
theorem squaredHellinger_sharedRecordingLaw_map_le_active
    (n : ℕ) {Y : Type*} [MeasurableSpace Y]
    (out : SharedRecordingHistory H A B n → Y) (hout : Measurable out)
    (active : (i : ℕ) → (SharedRecordingHistory H A B i × A) → Bool)
    (hpad : ∀ i p, active i p = false → C i p = D i p) :
    squaredHellinger ((sharedRecordingLaw μ S C n).map out)
        ((sharedRecordingLaw ν S D n).map out) ≤
      4 * squaredHellinger μ ν +
        4 * ∫ x, ∑ i : Fin n,
          if active i (recordedAugmentation i n i.isLt x) then
            sharedRecordingLocalLoss C D i (recordedAugmentation i n i.isLt x)
          else 0 ∂sharedRecordingLaw μ S C n := by
  have heq (i : ℕ) (p : SharedRecordingHistory H A B i × A) :
      (if active i p then sharedRecordingLocalLoss C D i p else 0) =
        sharedRecordingLocalLoss C D i p := by
    cases ha : active i p
    · simp [sharedRecordingLocalLoss, hpad i p ha]
    · simp
  simp only [heq]
  exact (squaredHellinger_map_le _ _ out hout).trans
    (squaredHellinger_sharedRecordingLaw_le μ ν S C D n)

end FiniteComparison
end SqrtDiffusion
