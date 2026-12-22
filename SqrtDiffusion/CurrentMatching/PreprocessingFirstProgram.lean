import DiffusionLower.Revision20261203.PreprocessingDataOnlyLoss
import SqrtDiffusion.CurrentMatching.PreprocessingTransport

/-! The actual two-stage execution compiled through its first output,
with only clean observations in the public initial label. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open DiffusionLower DiffusionLower.Revision20261203
variable {d N : ℕ} {Ω Λ Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Z]

def firstProgram (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ) :
    Algorithm (PairData d N × (Ω × Λ)) (PositiveQuery d) (Euc d) (Euc d) :=
  pullbackAlgorithmSeed (originalDataOnlyFlat A F)
    (fun p => ((p.1,()),p.2)) ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

theorem firstProgram_count (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (f : PositiveQuery d → Euc d) (p : PairData d N × (Ω × Λ)) :
    (firstProgram A F).queryCount f p=
      A.queryCount f (p.1,p.2.1)+originalFreshCost A F f ((p.1,p.2.1),p.2.2) :=
  (pullbackAlgorithmSeed_count _ _ _ _ _).trans
    (originalDataOnlyFlat_counts_and_result A F f p.1 p.2.1 p.2.2).1

theorem firstProgram_result (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (f : PositiveQuery d → Euc d) (p : PairData d N × (Ω × Λ))
    (hA : A.Halts f (p.1,p.2.1))
    (hF : F.Halts f ((p.1,A.result f (p.1,p.2.1)),p.2.2)) :
    (firstProgram A F).result f p=originalDataOnlyUncollapsedOut A F f p :=
  (pullbackAlgorithmSeed_result _ _ _ _ _).trans
    ((originalDataOnlyFlat_counts_and_result A F f p.1 p.2.1 p.2.2).2 hA hF)

theorem firstProgram_halts (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (f : PositiveQuery d → Euc d) (p : PairData d N × (Ω × Λ))
    (hA : A.Halts f (p.1,p.2.1))
    (hF : F.Halts f ((p.1,A.result f (p.1,p.2.1)),p.2.2)) :
    (firstProgram A F).Halts f p := by
  by_contra h
  have hh := firstProgram_count A F f p
  change (firstProgram A F).queryCount f p=A.queryCount f (p.1,p.2.1)+
    F.queryCount f ((p.1,A.result f (p.1,p.2.1)),p.2.2) at hh
  rw [(firstProgram A F).queryCount_eq_top_of_not_halts h,
    A.queryCount_eq_haltTime hA,F.queryCount_eq_haltTime hF] at hh
  exact ENNReal.add_ne_top.mpr ⟨by simp,by simp⟩ hh.symm

theorem measurable_first_count (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    {f : PositiveQuery d → Euc d} (hf : Measurable f) :
    Measurable ((firstProgram A F).queryCount f) := by
  classical
  apply Measurable.tsum
  intro i
  exact Measurable.ite ((firstProgram A F).measurableSet_active' hf i) measurable_const measurable_const

theorem firstProgram_expected_count (A : OriginalPrep d N Ω Z) (F : OriginalFresh d N Z Λ)
    (μ : Measure (PairData d N)) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (f : PositiveQuery d → Euc d) (hf : Measurable f)
    (hA : ∀ p, A.queryCount f p=(N:ℝ≥0∞)) :
    (firstProgram A F).expectedCount f (μ.prod (offline.prod fresh))=
      (N:ℝ≥0∞)+(∫⁻ p, originalFreshCost A F f p ∂(μ.prod offline).prod fresh) := by
  have hmap := (measurePreserving_prodAssoc μ offline fresh).map_eq
  unfold Algorithm.expectedCount
  rw [← hmap,lintegral_map (measurable_first_count A F hf) MeasurableEquiv.prodAssoc.measurable]
  have he (p : (PairData d N × Ω) × Λ) :
      (firstProgram A F).queryCount f (MeasurableEquiv.prodAssoc p)=
      (N:ℝ≥0∞)+originalFreshCost A F f p := by
    rw [firstProgram_count,hA]
    rfl
  simp_rw [he]
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]

end SqrtDiffusion.CurrentMatching.Preprocessing
