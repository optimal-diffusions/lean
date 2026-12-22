import DiffusionLower.Revision20261203.PreprocessingExactScoreFloor
import DiffusionLower.Revision20261203.PreprocessingAmbientActualConditional
import DiffusionLower.Revision20261203.PreprocessingDilationTraining

/-! Ordinary physical programs do not receive the exact-floor simulator's
tape. They can be inserted unchanged by pulling back only their actual
observed data and independent algorithm seed. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 900000

variable {N M d : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def exactFloorObserved {N M d : ℕ} (x : TrainingRunSeed N M d Ω) : PairData d N × Ω :=
  (x.2,x.1.2)

theorem exactFloorObserved_measurable : Measurable (exactFloorObserved (N:=N) (M:=M) (d:=d) (Ω:=Ω)) :=
  measurable_snd.prodMk (measurable_snd.comp measurable_fst)

def exactFloorStart (x : (Fin N → PhysicalTrainingSeed M d) × Ω) : TrainingRunState N M d Ω :=
  (((x,fun _ => 0),fun _ => 0),fun _ => 0)

theorem exactFloorStart_measurable : Measurable (exactFloorStart (N:=N) (M:=M) (d:=d) (Ω:=Ω)) :=
  ((measurable_id.prodMk measurable_const).prodMk measurable_const).prodMk measurable_const

def exactFloorStartLaw (N M d : ℕ) (offline : Measure Ω) : Measure (TrainingRunState N M d Ω) :=
  ((Measure.pi (fun _ : Fin N => physicalTrainingSeedLaw M d)).prod offline).map exactFloorStart

theorem exactFloorStartLaw_probability (hM : 0<M) (offline : Measure Ω) [IsProbabilityMeasure offline] :
    IsProbabilityMeasure (exactFloorStartLaw N M d offline) := by
  have h := physicalTrainingSeedLaw_probability (d:=d) hM
  let _ : IsProbabilityMeasure (physicalTrainingSeedLaw M d) := h
  exact (Measure.isProbabilityMeasure_map_iff exactFloorStart_measurable.aemeasurable).2 inferInstance

theorem exactFloorStart_observed_law (hM : 0<M) {B : ℝ} (hB : 0<B)
    (zPlus zMinus : Fin M → Euc d) (δ : ℝ) (noised : Bool) (u : Euc M)
    (hu : ∀ i, |u i|≤B) (offline : Measure Ω) [IsProbabilityMeasure offline] :
    (exactFloorStartLaw N M d offline).map (fun s =>
      exactFloorObserved (trueTrainingSeed zPlus zMinus B δ noised u s)) =
      (Measure.pi (fun _ : Fin N =>
        if noised then smoothed (signedPairPrior zPlus zMinus B u.ofLp) δ else
          signedPairPrior zPlus zMinus B u.ofLp)).prod offline := by
  let X := Fin N → PhysicalTrainingSeed M d
  let μ : Measure X := Measure.pi (fun _ : Fin N => physicalTrainingSeedLaw M d)
  let _ : IsProbabilityMeasure (physicalTrainingSeedLaw M d) := physicalTrainingSeedLaw_probability hM
  let _ : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let f : X → PairData d N := fun ξ i => sampledPhysicalTraining zPlus zMinus B δ noised u (ξ i)
  have hf : Measurable f := Measurable.of_eval (fun i =>
    (sampledPhysicalTraining_measurable _ _ _ _ _ _).comp (measurable_pi_apply i))
  let g : TrainingRunState N M d Ω → PairData d N × Ω :=
    fun s => exactFloorObserved (trueTrainingSeed zPlus zMinus B δ noised u s)
  have hg : Measurable g := exactFloorObserved_measurable.comp (trueTrainingSeed_measurable _ _ _ _ _ _)
  change ((μ.prod offline).map exactFloorStart).map g=_
  rw [Measure.map_map hg exactFloorStart_measurable]
  change (μ.prod offline).map (Prod.map f id)=_
  rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
  exact congrArg (fun p : Measure (PairData d N) => p.prod offline)
    (physicalTrainingData_exact_law (N:=N) hM hB zPlus zMinus δ noised u hu)

def exactFloorLiftOffline
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S) :
    Algorithm (TrainingRunSeed N M d Ω) (PositiveQuery d) (Euc d) S :=
  pullbackAlgorithmSeed A exactFloorObserved exactFloorObserved_measurable

def exactFloorLiftFresh
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d)) :
    Algorithm ((TrainingRunSeed N M d Ω × S) × Λ) (PositiveQuery d) (Euc d) (Euc d) :=
  pullbackAlgorithmSeed F (fun p => (((exactFloorObserved p.1.1).1,p.1.2),p.2))
    ((((measurable_snd.comp measurable_fst).prodMk measurable_snd).comp measurable_fst).prodMk measurable_snd)

theorem exactFloor_lifts_real_counts_and_output
    (A : Algorithm (PairData d N × Ω) (PositiveQuery d) (Euc d) S)
    (F : Algorithm ((PairData d N × S) × Λ) (PositiveQuery d) (Euc d) (Euc d))
    (oracle : PositiveQuery d → Euc d) (s : TrainingRunSeed N M d Ω) (l : Λ) :
    let p := exactFloorObserved s
    let A' := exactFloorLiftOffline A
    let F' := exactFloorLiftFresh F
    A'.queryCount oracle s=A.queryCount oracle p ∧
    F'.queryCount oracle ((s,A'.result oracle s),l)=F.queryCount oracle ((p.1,A.result oracle p),l) ∧
    F'.result oracle ((s,A'.result oracle s),l)=F.result oracle ((p.1,A.result oracle p),l) := by
  intro p A' F'
  refine ⟨?_,?_,?_⟩
  · simp only [A',exactFloorLiftOffline,pullbackAlgorithmSeed_count]
    rfl
  · simp only [A',F',exactFloorLiftOffline,exactFloorLiftFresh,pullbackAlgorithmSeed_result]
    rfl
  · simp only [A',F',exactFloorLiftOffline,exactFloorLiftFresh,pullbackAlgorithmSeed_result]
    rfl

end
end DiffusionLower.Revision20261203
