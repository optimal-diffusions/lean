import DiffusionLower.Revision20261203.PreprocessingDilationTraining
import DiffusionLower.Revision20261203.PreprocessingLabeledPhysicalOracle
import DiffusionLower.Revision20261203.PreprocessingLabeledConditionalFresh

/-! Two-phase, seed-by-seed physical adapter. Normalize observed values
only at the interface to the proof, not the saved state. Apply the
inverse dilation to each final sample, after the real fresh program. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {d N : ℕ} {δ : ℝ}
variable {S Ω Λ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Λ]
abbrev TrainingVector (d N : ℕ) := Fin N → Euc d

def physicalOfflineSeed (δ : ℝ) (x : TrainingVector d N × Ω) : TrainingVector d N × Ω :=
  (physicalDataset δ x.1,x.2)
def physicalFreshSeed (δ : ℝ) (x : (TrainingVector d N × S) × Λ) :
    (TrainingVector d N × S) × Λ :=
  ((physicalDataset δ x.1.1,x.1.2),x.2)

theorem physicalOfflineSeed_measurable : Measurable (physicalOfflineSeed (d:=d) (N:=N) (Ω:=Ω) δ) :=
  (physicalDataset_measurable.comp measurable_fst).prodMk measurable_snd
theorem physicalFreshSeed_measurable : Measurable (physicalFreshSeed (d:=d) (N:=N) (S:=S) (Λ:=Λ) δ) :=
  ((physicalDataset_measurable.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd

def normalizedOfflineProgram (hδ : 0<δ)
    (A : Algorithm (TrainingVector d N × Ω) (PositiveQuery d) (Euc d) S) :
    Algorithm (TrainingVector d N × Ω) (Query d) (Euc d) S :=
  (pullbackAlgorithmSeed (undilateAlgorithm A hδ id measurable_id)
    (physicalOfflineSeed δ) physicalOfflineSeed_measurable).readdress Subtype.val measurable_subtype_coe

def normalizedFreshProgram (hδ : 0<δ)
    (F : Algorithm ((TrainingVector d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d)) :
    Algorithm ((TrainingVector d N × S) × Λ) (Query d) (Euc d) (Euc d) :=
  (pullbackAlgorithmSeed (undilateAlgorithm F hδ (nativePosition δ) nativePosition_measurable)
    (physicalFreshSeed δ) physicalFreshSeed_measurable).readdress Subtype.val measurable_subtype_coe

theorem actual_two_phase_normalize_exact_all_counts (hδ : 0<δ)
    (A : Algorithm (TrainingVector d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((TrainingVector d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (f : Query d → Euc d) (D : TrainingVector d N) (ω : Ω) (l : Λ) :
    let fP := physicalReply δ (f ∘ Subtype.val) hδ
    let DP := physicalDataset δ D
    let stored := A.result fP (DP,ω)
    let storedN := (normalizedOfflineProgram hδ A).result f (D,ω)
    storedN=stored ∧
    (normalizedOfflineProgram hδ A).queryCount f (D,ω)=A.queryCount fP (DP,ω) ∧
    (normalizedFreshProgram hδ F).queryCount f ((D,storedN),l) =
      F.queryCount fP ((DP,stored),l) ∧
    (normalizedFreshProgram hδ F).result f ((D,storedN),l) =
      nativePosition δ (F.result fP ((DP,stored),l)) := by
  intro fP DP stored storedN
  have hS : storedN=stored := by
    unfold storedN normalizedOfflineProgram stored
    simp only [Algorithm.result_readdress,pullbackAlgorithmSeed_result,undilateAlgorithm_result,id_eq]
    rfl
  refine ⟨hS,?_,?_,?_⟩
  · simp only [normalizedOfflineProgram,Algorithm.queryCount_readdress,pullbackAlgorithmSeed_count,undilateAlgorithm_count]
    rfl
  · rw [hS]
    simp only [normalizedFreshProgram,Algorithm.queryCount_readdress,pullbackAlgorithmSeed_count,undilateAlgorithm_count]
    rfl
  · rw [hS]
    simp only [normalizedFreshProgram,Algorithm.result_readdress,pullbackAlgorithmSeed_result,undilateAlgorithm_result]
    rfl

theorem actual_normalized_conditional_output_is_dilated (hδ : 0<δ)
    (A : Algorithm (TrainingVector d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((TrainingVector d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (fresh : Measure Λ) (f : Query d → Euc d) (hf : Measurable f) (D : TrainingVector d N) (ω : Ω) :
    let fP := physicalReply δ (f ∘ Subtype.val) hδ
    let DP := physicalDataset δ D
    let stored := A.result fP (DP,ω)
    let storedN := (normalizedOfflineProgram hδ A).result f (D,ω)
    fresh.map (fun l => (normalizedFreshProgram hδ F).result f ((D,storedN),l)) =
      (fresh.map (fun l => F.result fP ((DP,stored),l))).map (nativePosition δ) := by
  intro fP DP stored storedN
  have hp : Measurable fP :=
    (measurable_const (a:=(Real.sqrt δ)⁻¹)).smul
      (hf.comp (measurable_subtype_coe.comp (dilationQuery_measurable hδ)))
  let g : Λ → Euc d := fun l => F.result fP ((DP,stored),l)
  have hm : Measurable (fun l : Λ => ((DP,stored),l)) := measurable_const.prodMk measurable_id
  have hg : Measurable g := (F.measurable_result' hp).comp hm
  change fresh.map _=(fresh.map g).map _
  rw [Measure.map_map nativePosition_measurable hg]
  congr 1
  funext l
  exact (actual_two_phase_normalize_exact_all_counts hδ A F f D ω l).2.2.2

theorem actual_labeled_physical_dataset_law {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Nonempty I] {r m M : ℕ}
    (hδ : 0<δ) (c : I → Euc r) (books : I → Dense.Revised.Book m M)
    (time : Fin N → ℝ) (hT : ∀ i, 0≤time i) (hm : 0<m) (hM : 1≤M)
    {β : ℝ} (hb : 0≤β) (hb1 : β≤1) :
    (Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw I r m M β)).map
      (fun latent => physicalDataset δ (actualDenseDataset c time latent books)) =
    Measure.pi (fun i => smoothed (Cloud.dilate (Real.sqrt δ) (ambientLabeledDensePrior c books β)) (δ*time i)) := by
  let P := ambientLabeledDensePrior c books β
  let _ : IsProbabilityMeasure P := ambientLabeledPrior_probability c
    (fun i => Dense.Revised.prior (books i) β)
    (fun i => Dense.Revised.isProbabilityMeasure_prior hm hM _ hb hb1)
  let L := Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw I r m M β)
  let f : (Fin N → denseTrainingRowSeed I r m M) → TrainingVector (r+m) N :=
    fun latent => actualDenseDataset c time latent books
  have hf : Measurable f := by
    let g := fun p : DenseBookArray I m M × DenseLatentTraining I r m M N =>
      actualDenseDataset c time p.2 p.1
    have hg : Measurable g := actualDenseDataset_joint_measurable c time
    let attach : DenseLatentTraining I r m M N → DenseBookArray I m M × DenseLatentTraining I r m M N :=
      fun u => (books,u)
    have hA : Measurable attach := measurable_const.prodMk measurable_id
    change Measurable (g ∘ attach)
    exact hg.comp hA
  change L.map (physicalDataset δ ∘ f)=_
  rw [← Measure.map_map physicalDataset_measurable hf,
    show L.map f=Measure.pi (fun i => smoothed P (time i)) from actualDenseDataset_law c books time hm hM hb hb1]
  exact actual_iid_normalize_physical_training hδ P time hT

end
end DiffusionLower.Revision20261203
