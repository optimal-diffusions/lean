import DiffusionLower.Revision20261203.PreprocessingActualTraining
import DiffusionLower.Revision20261203.PreprocessingFirstFreshCap
import DiffusionLower.Revision20261203.PreprocessingConditionalTransfer

/-! Complete capped original preprocessing followed by only an input-
independent fresh random seed. The analyst may keep the independent
training-generation seeds; the ordinary algorithm may ignore them. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section

variable {Ω T Ωf : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace Ωf]
  {N M d : ℕ}

local notation "S" => TrainingRunSeed N M d Ω
local notation "R" => TrainingRunState N M d Ω
local notation "Offline" => (Algorithm S (PositiveQuery d) (Euc d) T)
local notation "Online" => (Algorithm ((S × T) × Ωf) (PositiveQuery d) (Euc d) (Euc d))

def actualCappedSchedule (A : Offline) (zPlus zMinus : Fin M → Euc d) (B δ : ℝ)
    (noised : Bool) (J : ℕ) : List (ScalarMeasurementStep R M) :=
  actualTrainingSchedule zPlus zMinus B δ noised ++ actualOfflineScalarSchedule A zPlus zMinus B J

theorem actualCappedSchedule_length (A : Offline) (zPlus zMinus : Fin M → Euc d) (B δ : ℝ)
    (noised : Bool) (J : ℕ) :
    (actualCappedSchedule A zPlus zMinus B δ noised J).length=N+(d+1)*J := by
  simp [actualCappedSchedule,actualTrainingSchedule,actualOfflineScalarSchedule_length]

theorem actualCappedSchedule_exact_data_transcript (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (A : Offline) (zPlus zMinus : Fin M → Euc d) (δ : ℝ) (noised : Bool)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (J : ℕ) (s : R) :
    let r := (actualCappedSchedule A zPlus zMinus B δ noised J).foldl (fun s t => t.run u s) s
    let seed : S := (s.1.1.1, fun i => sampledPhysicalTraining zPlus zMinus B δ noised u (trainingRunTape s i))
    r.1.1=seed ∧ offlineTranscriptAt r.1 J=A.transcript (trueSignedScore zPlus zMinus B u) seed J := by
  unfold actualCappedSchedule
  rw [List.foldl_append,actualTrainingSchedule_data]
  exact actualOfflineScalarSchedule_transcript hM hB A zPlus zMinus u hu J _ _ _

def actualCappedKernel (A : Offline) (C : Online) (fallback : Euc d) (J n : ℕ)
    (μ : Measure Ωf) : Kernel (GaussianStage R M n) (Euc d) :=
  (Kernel.id ×ₖ Kernel.const (GaussianStage R M n) μ).map
    (fun p : GaussianStage R M n × Ωf => cappedFirstFresh A C fallback p.1.val.1.1 p.2 J)

theorem actualCappedKernel_markov (A : Offline) (C : Online) (fallback : Euc d)
    (J n : ℕ) (μ : Measure Ωf) [IsProbabilityMeasure μ] :
    IsMarkovKernel (actualCappedKernel (M:=M) A C fallback J n μ) := by
  have hState : Measurable (fun p : GaussianStage R M n × Ωf => p.1.val.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
  exact Kernel.IsMarkovKernel.map _ ((cappedFirstFresh_measurable A C fallback J).comp
    (hState.prodMk measurable_snd))

theorem actualCappedKernel_apply (A : Offline) (C : Online) (fallback : Euc d)
    (J n : ℕ) (μ : Measure Ωf) [IsProbabilityMeasure μ] (s : GaussianStage R M n) :
    actualCappedKernel A C fallback J n μ s =
      μ.map (fun ω => cappedFirstFresh A C fallback s.val.1.1 ω J) := by
  have hState : Measurable (fun p : GaussianStage R M n × Ωf => p.1.val.1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
  have hf : Measurable (fun p : GaussianStage R M n × Ωf =>
      cappedFirstFresh A C fallback p.1.val.1.1 p.2 J) :=
    (cappedFirstFresh_measurable A C fallback J).comp (hState.prodMk measurable_snd)
  unfold actualCappedKernel
  rw [Kernel.map_apply _ hf,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hf measurable_prodMk_left]
  rfl

end
end DiffusionLower.Revision20261203
