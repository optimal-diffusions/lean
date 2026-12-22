import DiffusionLower.Revision20261203.PreprocessingSequentialCounts
import DiffusionLower.Revision20261203.PreprocessingRemark38RateAssembly

/-! Data-only reduction of Remark 3.8. Preprocessing and the first
fresh draw become one bona fide positive-query execution, with only
the original observed data as prior information. -/
open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1300000

variable {d N : ℕ} {δ esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def originalEmptyPreprocessor : OriginalPrep d N Unit Unit where
  query := fun _ _ _ => ⟨(1,0),by norm_num⟩
  stop := fun _ _ _ => true
  out := fun _ _ _ => ()
  measurable_query := fun _ => measurable_const
  measurable_stop := fun _ => measurable_const
  measurable_out := fun _ => measurable_const

theorem originalEmptyPreprocessor_count (f : PositiveQuery d → Euc d) (p : PairData d N × Unit) :
    (originalEmptyPreprocessor (d:=d) (N:=N)).queryCount f p=0 := by
  unfold Algorithm.queryCount
  have hh (n : ℕ) : ¬(originalEmptyPreprocessor (d:=d) (N:=N)).Active f p n := by
    intro h
    have := h 0 (Nat.zero_le _)
    contradiction
  simp [hh]

def originalDataOnlyFreshInput :
    ((PairData d N × Ω) × S) × Λ → (PairData d N × S) × Λ :=
  fun p => ((p.1.1.1,p.1.2),p.2)

theorem originalDataOnlyFreshInput_measurable :
    Measurable (originalDataOnlyFreshInput (d:=d) (N:=N) (Ω:=Ω) (Λ:=Λ) (S:=S)) :=
  (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd

def originalDataOnlyAttach :
    (PairData d N × Unit) × (Ω × Λ) → (PairData d N × Ω) × Λ :=
  fun p => ((p.1.1,p.2.1),p.2.2)

theorem originalDataOnlyAttach_measurable :
    Measurable (originalDataOnlyAttach (d:=d) (N:=N) (Ω:=Ω) (Λ:=Λ)) :=
  ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)

def originalDataOnlyFlat (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) :
    OriginalFresh d N Unit (Ω × Λ) :=
  pullbackAlgorithmSeed
    (sequentialAlgorithm A (pullbackAlgorithmSeed F originalDataOnlyFreshInput originalDataOnlyFreshInput_measurable))
    originalDataOnlyAttach originalDataOnlyAttach_measurable

theorem originalDataOnlyFlat_counts_and_result (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (f : PositiveQuery d → Euc d) (D : PairData d N) (ω : Ω) (l : Λ) :
    (originalDataOnlyFlat A F).queryCount f ((D,()),(ω,l))=
      A.queryCount f (D,ω)+originalFreshCost A F f ((D,ω),l) ∧
    (A.Halts f (D,ω) → F.Halts f ((D,A.result f (D,ω)),l) →
      (originalDataOnlyFlat A F).result f ((D,()),(ω,l))=F.result f ((D,A.result f (D,ω)),l)) := by
  let F' := pullbackAlgorithmSeed F (originalDataOnlyFreshInput (Ω:=Ω)) originalDataOnlyFreshInput_measurable
  have H := sequential_queryCount_and_result A F' f ((D,ω),l)
  let G := sequentialAlgorithm A F'
  let z : ((PairData d N × Ω) × S) × Λ := (((D,ω),A.result f (D,ω)),l)
  have hz : originalDataOnlyFreshInput z=((D,A.result f (D,ω)),l) := rfl
  have hStop (n : ℕ) : F'.stopped f z n=F.stopped f (originalDataOnlyFreshInput z) n :=
    pullbackAlgorithmSeed_stopped _ _ _ _ _ _
  change G.queryCount f ((D,ω),l)=A.queryCount f (D,ω)+F'.queryCount f z ∧ _ at H
  have hEq : F'.queryCount f z=originalFreshCost A F f ((D,ω),l) :=
    pullbackAlgorithmSeed_count _ _ _ _ _
  have hG : (originalDataOnlyFlat A F).queryCount f ((D,()),(ω,l))=G.queryCount f ((D,ω),l) :=
    pullbackAlgorithmSeed_count _ _ _ _ _
  refine ⟨hG.trans (H.1.trans (congrArg (fun u => A.queryCount f (D,ω)+u) hEq)),fun hA hF => ?_⟩
  have hF' : F'.Halts f z := by
    obtain ⟨n,hn⟩ := hF
    exact ⟨n,(hStop n).trans (hz.symm ▸ hn)⟩
  have hR : (originalDataOnlyFlat A F).result f ((D,()),(ω,l))=G.result f ((D,ω),l) :=
    pullbackAlgorithmSeed_result _ _ _ _ _
  exact hR.trans ((H.2 hA hF').trans (pullbackAlgorithmSeed_result _ _ _ _ _))

def originalDataOnlyUncollapsedOut (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (f : PositiveQuery d → Euc d) (p : PairData d N × (Ω × Λ)) : Euc d :=
  F.result f ((p.1,A.result f (p.1,p.2.1)),p.2.2)

def originalDataOnlyTotalCost (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (f : PositiveQuery d → Euc d) (p : PairData d N × (Ω × Λ)) : ℝ≥0∞ :=
  A.queryCount f (p.1,p.2.1)+originalFreshCost A F f ((p.1,p.2.1),p.2.2)

theorem originalDataOnlyUncollapsedOut_measurable (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    {f : PositiveQuery d → Euc d} (hf : Measurable f) :
    Measurable (originalDataOnlyUncollapsedOut A F f) := by
  let e : PairData d N × (Ω × Λ) → PairData d N × Ω := fun p => (p.1,p.2.1)
  have he : Measurable e := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  let g : PairData d N × (Ω × Λ) → (PairData d N × S) × Λ :=
    fun p => ((p.1,A.result f (e p)),p.2.2)
  have hg : Measurable g := (measurable_fst.prodMk ((A.measurable_result' hf).comp he)).prodMk
    (measurable_snd.comp measurable_snd)
  exact (F.measurable_result' hf).comp hg

theorem originalDataOnlyTotalCost_measurable (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    {f : PositiveQuery d → Euc d} (hf : Measurable f) :
    Measurable (originalDataOnlyTotalCost A F f) := by
  let g : PairData d N × (Ω × Λ) → (PairData d N × Unit) × (Ω × Λ) := fun p => ((p.1,()),p.2)
  have hg : Measurable g := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hG : Measurable ((originalDataOnlyFlat A F).queryCount f) := by
    classical
    apply Measurable.tsum
    intro i
    exact Measurable.ite ((originalDataOnlyFlat A F).measurableSet_active' hf i) measurable_const measurable_const
  have he (p : PairData d N × (Ω × Λ)) :
      originalDataOnlyTotalCost A F f p=(originalDataOnlyFlat A F).queryCount f (g p) :=
    (originalDataOnlyFlat_counts_and_result A F f p.1 p.2.1 p.2.2).1.symm
  rw [funext he]
  exact hG.comp hg

end
end DiffusionLower.Revision20261203
