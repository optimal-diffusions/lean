import SqrtDiffusion.CurrentMatching.ExactObservedLaw
import SqrtDiffusion.CurrentMatching.ExactFreshSuppression

/-! A zero-query output kernel of the actual adaptive linear transcript.
Its only fresh randomness is independent of the original offline tape. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear ExactFresh
variable {M n J N ℓ : ℕ} [NeZero M] [NeZero J]
  {Ω Λ T : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace T]

abbrev ScalarStage (M n J N ℓ : ℕ) (Ω : Type*) := GaussianStage (FullState M n J N Ω) M ℓ

def stageArgs (A : OriginalPrep (dim n J) N Ω T)
    (p : ScalarStage M n J N ℓ Ω × Λ) : (PairData (dim n J) N × T) × Λ :=
  let w := p.1.val.1
  let seed := originalSeed w.1.1
  ((seed.1,A.out N seed (transcriptAt w.1 N)),p.2)

omit [NeZero M] [NeZero J] in
theorem measurable_stageArgs (A : OriginalPrep (dim n J) N Ω T) :
    Measurable (stageArgs (M:=M) (ℓ:=ℓ) (Λ:=Λ) A) := by
  have hw : Measurable (fun p : ScalarStage M n J N ℓ Ω × Λ => p.1.val.1) :=
    measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)
  have hseed := measurable_originalSeed.comp (measurable_fst.comp (measurable_fst.comp hw))
  have htr := (measurable_transcriptAt N).comp (measurable_fst.comp hw)
  exact ((measurable_fst.comp hseed).prodMk ((A.measurable_out N).comp (hseed.prodMk htr))).prodMk measurable_snd

def stageZeroKernel (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (fresh : Measure Λ) : Kernel (ScalarStage M n J N ℓ Ω) (Euc (dim n J)) :=
  (Kernel.id ×ₖ Kernel.const _ fresh).map (suppress F 0 ∘ stageArgs A)

instance stageZeroKernel_markov (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] :
    IsMarkovKernel (stageZeroKernel (M:=M) (ℓ:=ℓ) A F fresh) :=
  Kernel.IsMarkovKernel.map _ ((measurable_suppress F 0).comp (measurable_stageArgs A))

omit [NeZero M] [NeZero J] in
theorem stageZeroKernel_apply (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh] (s : ScalarStage M n J N ℓ Ω) :
    stageZeroKernel A F fresh s = fresh.map (fun w => suppress F 0 (stageArgs A (s,w))) := by
  rw [stageZeroKernel,Kernel.map_apply _ ((measurable_suppress F 0).comp (measurable_stageArgs A)),
    Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map ((measurable_suppress F 0).comp (measurable_stageArgs A)) measurable_prodMk_left]
  rfl

def nativeFresh (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f) :
    Algorithm ((PairData (dim n J) N × Ω) × Λ) (PositiveQuery (dim n J)) (Euc (dim n J)) (Euc (dim n J)) :=
  pullbackAlgorithmSeed F (fun p => ((p.1.1,A.result f p.1),p.2))
    ((measurable_fst.comp measurable_fst).prodMk ((A.measurable_result' hf).comp measurable_fst) |>.prodMk measurable_snd)

omit [NeZero M] [NeZero J] in
theorem nativeFresh_count (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f)
    (p : (PairData (dim n J) N × Ω) × Λ) :
    (nativeFresh A F f hf).queryCount f p = originalFreshCost A F f p :=
  pullbackAlgorithmSeed_count _ _ _ _ _

omit [NeZero M] [NeZero J] in
theorem nativeFresh_result (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f)
    (p : (PairData (dim n J) N × Ω) × Λ) :
    (nativeFresh A F f hf).result f p = F.result f ((p.1.1,A.result f p.1),p.2) :=
  pullbackAlgorithmSeed_result _ _ _ _ _

theorem stageZeroKernel_at_actual_run {B R : ℝ} (hB : 0<B) (u : Euc M) (hu : ∀ i, |u i|≤B)
    (zPlus zMinus : Fin M → Euc n) (hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤R^2)
    (A : OriginalPrep (dim n J) N Ω T) (F : OriginalFresh (dim n J) N T Λ)
    (fresh : Measure Λ) [IsProbabilityMeasure fresh]
    (f : PositiveQuery (dim n J) → Euc (dim n J)) (hf : Measurable f)
    (heq : f = fun q => exactScore (prior (signedPairPrior zPlus zMinus B u.ofLp) J) q.val.1 q.val.2)
    (hExact : ∀ s, A.haltTime f s = N) (ω : CollectorSeed M n J N Ω) :
    let steps := twoPhase A zPlus zMinus B
    let L := scalarScheduleProgram steps
    stageZeroKernel A F fresh (L.runStage (initialState ω) u steps.length) =
      fresh.map (fun w => suppress (nativeFresh A F f hf) 0 (observedSeed zPlus zMinus B u ω,w)) := by
  intro steps L
  rw [stageZeroKernel_apply]
  congr 1
  funext w
  have h := actual_twoPhase_transcript hB u hu zPlus zMinus hZ A ω
  change originalSeed (L.runStage (initialState ω) u steps.length).val.1.1.1 = _ ∧
    transcriptAt (L.runStage (initialState ω) u steps.length).val.1.1 N = _ at h
  change suppress F 0 (((originalSeed (L.runStage (initialState ω) u steps.length).val.1.1.1).1,
    A.out N (originalSeed (L.runStage (initialState ω) u steps.length).val.1.1.1)
      (transcriptAt (L.runStage (initialState ω) u steps.length).val.1.1 N)),w) = _
  rw [h.1,h.2,← heq]
  have hr : A.out N (observedSeed zPlus zMinus B u ω)
      (A.transcript f (observedSeed zPlus zMinus B u ω) N) = A.result f (observedSeed zPlus zMinus B u ω) := by
    rw [Algorithm.result,hExact]
  rw [hr]
  rfl

end SqrtDiffusion.CurrentMatching.ExactProduct
