import DiffusionLower.Revision20261203.PreprocessingPhysicalTraining
import DiffusionLower.Revision20261203.PreprocessingActualOffline

/-! Sequentially simulate the actual iid observations with expended
latent linear measurements. The resulting field algorithm is reseeded
with the genuine simulated data, never with the latent vector. -/

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {N M d : ℕ}

abbrev TrainingRunSeed (N M d : ℕ) (Ω : Type*) :=
  (((Fin N → PhysicalTrainingSeed M d) × Ω) × (Fin N → Euc d))

abbrev TrainingRunState (N M d : ℕ) (Ω : Type*) :=
  ((TrainingRunSeed N M d Ω × (ℕ → Euc d)) × (Fin (d+1) → ℝ))

local notation "P" => TrainingRunState N M d Ω

def trainingRunData (s : P) : Fin N → Euc d := s.1.1.2

def trainingRunTape (s : P) : Fin N → PhysicalTrainingSeed M d := s.1.1.1.1

def actualTrainingStep (zPlus zMinus : Fin M → Euc d) (B δ : ℝ) (noised : Bool) (i : Fin N) :
    ScalarMeasurementStep P M := by
  let sample := fun p : P × ℝ =>
    oneTrainingPostprocess zPlus zMinus B δ noised (trainingRunTape p.1 i) p.2
  have hs : Measurable sample := by
    have ht : Measurable (fun p : P × ℝ => trainingRunTape p.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))))
    exact (oneTrainingPostprocess_measurable _ _ _ _ _).comp (ht.prodMk measurable_snd)
  refine ⟨fun s => signedTrainingRow (trainingRunTape s i).1.1,
    fun p => (((p.1.1.1.1,Function.update (trainingRunData p.1) i (sample p)),p.1.1.2),p.1.2),?_,?_⟩
  · have ht : Measurable (fun s : P => trainingRunTape s i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    exact (measurable_of_countable (signedTrainingRow (M:=M))).comp
      (measurable_fst.comp (measurable_fst.comp ht))
  · have hData : Measurable (fun p : P × ℝ => Function.update (trainingRunData p.1) i (sample p)) := by
      apply Measurable.of_eval
      intro j
      by_cases h : j=i
      · subst j
        simpa only [Function.update_self] using hs
      · simp only [Function.update_of_ne h]
        exact (measurable_pi_apply j).comp (measurable_snd.comp
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    exact ((((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
      hData).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst))

def actualTrainingSchedule (zPlus zMinus : Fin M → Euc d) (B δ : ℝ) (noised : Bool) :
    List (ScalarMeasurementStep P M) :=
  List.ofFn (actualTrainingStep zPlus zMinus B δ noised)

private theorem trainingFold (zPlus zMinus : Fin M → Euc d) (B δ : ℝ) (noised : Bool)
    (u : Euc M) (s : P) (I : List (Fin N)) :
    ((I.map (actualTrainingStep (Ω:=Ω) zPlus zMinus B δ noised)).foldl (fun s r => r.run u s) s) =
      (((s.1.1.1,fun i => if i∈I then sampledPhysicalTraining zPlus zMinus B δ noised u (trainingRunTape s i)
        else trainingRunData s i),s.1.2),s.2) := by
  induction I generalizing s with
  | nil => simp [trainingRunData]
  | cons i I ih =>
    let s' := (((s.1.1.1,Function.update (trainingRunData s) i
      (sampledPhysicalTraining zPlus zMinus B δ noised u (trainingRunTape s i))),s.1.2),s.2)
    change ((I.map (actualTrainingStep (Ω:=Ω) zPlus zMinus B δ noised)).foldl (fun s r => r.run u s) s')=_
    rw [ih]
    congr 3
    funext j
    change (if j∈I then sampledPhysicalTraining zPlus zMinus B δ noised u (trainingRunTape s j) else
      Function.update (trainingRunData s) i
        (sampledPhysicalTraining zPlus zMinus B δ noised u (trainingRunTape s i)) j) = _
    by_cases h : j=i
    · subst j
      by_cases hI : i∈I <;> simp [hI]
    · simp [h]

theorem actualTrainingSchedule_data (zPlus zMinus : Fin M → Euc d) (B δ : ℝ) (noised : Bool)
    (u : Euc M) (s : P) :
    ((actualTrainingSchedule zPlus zMinus B δ noised).foldl (fun s r => r.run u s) s) =
      (((s.1.1.1,fun i => sampledPhysicalTraining zPlus zMinus B δ noised u (trainingRunTape s i)),s.1.2),s.2) := by
  unfold actualTrainingSchedule
  have h : List.ofFn (actualTrainingStep (Ω:=Ω) zPlus zMinus B δ noised) =
      (List.ofFn (id : Fin N → Fin N)).map (actualTrainingStep (Ω:=Ω) zPlus zMinus B δ noised) := by
    simp [List.map_ofFn]
  rw [h,trainingFold]
  simp

end
end DiffusionLower.Revision20261203
