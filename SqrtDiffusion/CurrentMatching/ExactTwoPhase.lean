import SqrtDiffusion.CurrentMatching.ExactCleanCollector
import SqrtDiffusion.CurrentMatching.ExactProductCompiler
import DiffusionLower.Revision20261203.PreprocessingDilationTraining
import DiffusionLower.Revision20261203.PreprocessingExactFloorOriginalProtocol

/-! The literal clean-data phase followed by the original adaptive
preprocessing score phase, using exactly NJ(n+2) scalar measurements. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set InnerProductSpace
open scoped ENNReal BigOperators RealInnerProductSpace
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 ExactLinear
variable {M n J N : ℕ} [NeZero M] [NeZero J] {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

abbrev CleanState (M n J N : ℕ) (Ω : Type*) :=
  Remember (CollectorSeed M n J N Ω) (Euc (dim n J)) × Buffer (Fintype.card (Fin J)-1)
abbrev FullState (M n J N : ℕ) (Ω : Type*) :=
  Remember (CleanState M n J N Ω) (Euc (dim n J)) × Buffer (Fintype.card (RowAlphabet n J)-1)

def liftClean (a : ScalarMeasurementStep (CleanState M n J N Ω) M) :
    ScalarMeasurementStep (FullState M n J N Ω) M :=
  ⟨fun s => a.row s.1.1,
    fun p => ((a.act (p.1.1.1,p.2),p.1.1.2),p.1.2),
    a.row_measurable.comp (measurable_fst.comp measurable_fst),
    ((a.act_measurable.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk (measurable_snd.comp measurable_fst)⟩

omit [NeZero M] [NeZero J] in
theorem liftClean_fold (steps : List (ScalarMeasurementStep (CleanState M n J N Ω) M))
    (u : Euc M) (s : FullState M n J N Ω) :
    (steps.map liftClean).foldl (fun s r => r.run u s) s =
      ((steps.foldl (fun s r => r.run u s) s.1.1,s.1.2),s.2) := by
  induction steps generalizing s with
  | nil => rfl
  | cons a steps ih =>
    change (steps.map liftClean).foldl (fun s r => r.run u s) ((a.run u s.1.1,s.1.2),s.2) = _
    rw [ih]
    rfl

def originalSeed (s : CleanState M n J N Ω) : PairData (dim n J) N × Ω :=
  (transcriptAt s.1 N,s.1.1.2)

omit [NeZero M] [NeZero J] in
theorem measurable_originalSeed : Measurable (originalSeed (M:=M) (n:=n) (J:=J) (N:=N) (Ω:=Ω)) :=
  ((measurable_transcriptAt N).comp measurable_fst).prodMk
    (measurable_snd.comp (measurable_fst.comp measurable_fst))

def offlineAlgorithm (A : OriginalPrep (dim n J) N Ω T) :
    Algorithm (CleanState M n J N Ω) (PositiveQuery (dim n J)) (Euc (dim n J)) T :=
  pullbackAlgorithmSeed A originalSeed measurable_originalSeed

def twoPhase (A : OriginalPrep (dim n J) N Ω T) (zPlus zMinus : Fin M → Euc n) (B : ℝ) :
    List (ScalarMeasurementStep (FullState M n J N Ω) M) :=
  (schedule (collector M n J N Ω) (cleanImplementation zPlus zMinus B J) N).map liftClean ++
    schedule (offlineAlgorithm A) (scoreImplementation zPlus zMinus B J) N

theorem twoPhase_length (A : OriginalPrep (dim n J) N Ω T) (zPlus zMinus : Fin M → Euc n) (B : ℝ) :
    (twoPhase A zPlus zMinus B).length = N*J*(n+2) := by
  rw [twoPhase,List.length_append,List.length_map,clean_schedule_length,score_schedule_length]
  ring

theorem twoPhase_transcript (A : OriginalPrep (dim n J) N Ω T) (zPlus zMinus : Fin M → Euc n) (B : ℝ)
    (u : Euc M) (ω : CollectorSeed M n J N Ω)
    (initClean initScore : ℕ → Euc (dim n J))
    (vClean : Buffer (Fintype.card (Fin J)-1)) (vScore : Buffer (Fintype.card (RowAlphabet n J)-1)) :
    let initial : FullState M n J N Ω := ((((ω,initClean),vClean),initScore),vScore)
    let w := (twoPhase A zPlus zMinus B).foldl (fun s r => r.run u s) initial
    originalSeed w.1.1 = (fun i => cleanSample zPlus zMinus B J u (ω.1 i),ω.2) ∧
      transcriptAt w.1 N = A.transcript ((scoreImplementation zPlus zMinus B J).field u)
        (fun i => cleanSample zPlus zMinus B J u (ω.1 i),ω.2) N := by
  intro initial w
  let c := (schedule (collector M n J N Ω) (cleanImplementation zPlus zMinus B J) N).foldl
    (fun s r => r.run u s) ((ω,initClean),vClean)
  have hc := clean_schedule_data zPlus zMinus B u ω initClean vClean
  change c.1.1=ω ∧ transcriptAt c.1 N = _ at hc
  have hseed : originalSeed c = (fun i => cleanSample zPlus zMinus B J u (ω.1 i),ω.2) := by
    change (transcriptAt c.1 N,c.1.1.2) = _
    apply Prod.ext
    · exact hc.2
    · exact congrArg (fun z : CollectorSeed M n J N Ω => z.2) hc.1
  have hw : w = (schedule (offlineAlgorithm A) (scoreImplementation zPlus zMinus B J) N).foldl
      (fun s r => r.run u s) ((c,initScore),vScore) := by
    dsimp [w]
    rw [twoPhase,List.foldl_append,liftClean_fold]
  rw [hw]
  have h := schedule_transcript (offlineAlgorithm A) (scoreImplementation zPlus zMinus B J) u N c initScore vScore
  refine ⟨?_,?_⟩
  · exact (congrArg originalSeed h.1).trans hseed
  · rw [h.2]
    rw [offlineAlgorithm,pullbackAlgorithmSeed_transcript,hseed]

end SqrtDiffusion.CurrentMatching.ExactProduct
