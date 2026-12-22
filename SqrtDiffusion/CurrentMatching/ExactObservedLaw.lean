import SqrtDiffusion.CurrentMatching.ExactTwoPhase

/-! The simulated collected data have exactly the original independent
clean law and private preprocessing seed. No latent coordinate is exposed. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear
variable {M n J N : ℕ} [NeZero M] [NeZero J] {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

def initialState (ω : CollectorSeed M n J N Ω) : FullState M n J N Ω :=
  ((((ω,fun _ => 0),fun _ => 0),fun _ => 0),fun _ => 0)

omit [NeZero M] [NeZero J] in
theorem measurable_initialState : Measurable (initialState (M:=M) (n:=n) (J:=J) (N:=N) (Ω:=Ω)) :=
  (((measurable_id.prodMk measurable_const).prodMk measurable_const).prodMk measurable_const).prodMk measurable_const

def collectorSeedLaw (offline : Measure Ω) : Measure (CollectorSeed M n J N Ω) :=
  (Measure.pi (fun _ : Fin N => cleanSeedLaw M n J)).prod offline

instance collectorSeedLaw_probability (offline : Measure Ω) [IsProbabilityMeasure offline] :
    IsProbabilityMeasure (collectorSeedLaw (M:=M) (n:=n) (J:=J) (N:=N) offline) := by
  unfold collectorSeedLaw
  infer_instance

def scalarSeedLaw (offline : Measure Ω) : Measure (FullState M n J N Ω) :=
  (collectorSeedLaw offline).map initialState

instance scalarSeedLaw_probability (offline : Measure Ω) [IsProbabilityMeasure offline] :
    IsProbabilityMeasure (scalarSeedLaw (M:=M) (n:=n) (J:=J) (N:=N) offline) :=
  (Measure.isProbabilityMeasure_map_iff measurable_initialState.aemeasurable).2 inferInstance

def observedSeed (zPlus zMinus : Fin M → Euc n) (B : ℝ) (u : Euc M)
    (ω : CollectorSeed M n J N Ω) : PairData (dim n J) N × Ω :=
  (fun i => cleanSample zPlus zMinus B J u (ω.1 i),ω.2)

omit [NeZero M] [NeZero J] in
theorem measurable_observedSeed (zPlus zMinus : Fin M → Euc n) (B : ℝ) (u : Euc M) :
    Measurable (observedSeed (J:=J) (N:=N) (Ω:=Ω) zPlus zMinus B u) :=
  (Measurable.of_eval fun i => (measurable_cleanSample zPlus zMinus B J u).comp
    ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd

omit [NeZero J] in
theorem observedSeed_law {B : ℝ} (hB : 0<B) (u : Euc M) (hu : ∀ i, |u i|≤B)
    (zPlus zMinus : Fin M → Euc n) (offline : Measure Ω) [IsProbabilityMeasure offline] :
    (collectorSeedLaw (M:=M) (n:=n) (J:=J) (N:=N) offline).map (observedSeed zPlus zMinus B u) =
      (trainingLaw N (prior (signedPairPrior zPlus zMinus B u.ofLp) J)).prod offline := by
  let := signedPair_probability (NeZero.pos M) zPlus zMinus hB u.ofLp hu
  let f := fun w : Fin N → CleanSeed M n J => fun i => cleanSample zPlus zMinus B J u (w i)
  have hf : Measurable f := Measurable.of_eval fun i => (measurable_cleanSample zPlus zMinus B J u).comp (measurable_pi_apply i)
  change ((Measure.pi (fun _ : Fin N => cleanSeedLaw M n J)).prod offline).map (Prod.map f id) = _
  rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
  congr 1
  rw [Measure.pi_map_pi (fun _ => (measurable_cleanSample zPlus zMinus B J u).aemeasurable)]
  simp only [cleanSample_law (NeZero.pos M) hB u hu,trainingLaw]

theorem actual_twoPhase_transcript {B R : ℝ} (hB : 0<B) (u : Euc M) (hu : ∀ i, |u i|≤B)
    (zPlus zMinus : Fin M → Euc n) (hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤R^2)
    (A : OriginalPrep (dim n J) N Ω T) (ω : CollectorSeed M n J N Ω) :
    let steps := twoPhase A zPlus zMinus B
    let w := ((scalarScheduleProgram steps).runStage (initialState ω) u steps.length).val.1
    originalSeed w.1.1 = observedSeed zPlus zMinus B u ω ∧
      transcriptAt w.1 N = A.transcript
        (fun q : PositiveQuery (dim n J) => exactScore (prior (signedPairPrior zPlus zMinus B u.ofLp) J) q.val.1 q.val.2)
        (observedSeed zPlus zMinus B u ω) N := by
  intro steps w
  have hw : w = steps.foldl (fun s r => r.run u s) (initialState ω) := by
    dsimp [w]
    rw [AdaptiveLinearProgram.runStage_public_state,scalarScheduleProgram_final]
  rw [hw]
  have hField : (scoreImplementation zPlus zMinus B J).field u =
      fun q : PositiveQuery (dim n J) => exactScore (prior (signedPairPrior zPlus zMinus B u.ofLp) J) q.val.1 q.val.2 :=
    funext (scoreImplementation_field (NeZero.pos M) hB u hu zPlus zMinus hZ J)
  have h := twoPhase_transcript A zPlus zMinus B u ω (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  simpa only [hField,initialState,observedSeed,steps] using h

end SqrtDiffusion.CurrentMatching.ExactProduct
