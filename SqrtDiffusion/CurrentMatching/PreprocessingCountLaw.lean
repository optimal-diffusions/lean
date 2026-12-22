import SqrtDiffusion.CurrentMatching.PreprocessingRealization

/-! Exact fresh-cost transport, including infinite counts, averaged over the
same clean data and completed offline triples. No offline cost is counted. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203

variable {d N : ℕ} {T : PublicTwoStage d N}

def privateFreshCount (A : Realization T) {D δ esc : ℝ} (I : Input d D δ esc) : ℝ≥0∞ :=
  ∫⁻ p, originalFreshCost (prepProgram A) (freshProgram A) I.positiveOracle p
    ∂(originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw).prod tapeLaw

def privateFreshCountOn (A : Realization T) {D δ esc : ℝ} (S : Set (Input d D δ esc)) : ℝ≥0∞ :=
  ⨆ I : S, privateFreshCount A I.val

theorem fresh_count_law (A : Realization T) {D δ esc : ℝ} (I : Input d D δ esc) :
    privateFreshCount A I = publicFreshCount T I := by
  let ν := originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw
  let dataset := observedDataset A I.positiveOracle
  have hdata : Measurable dataset := measurable_observedDataset A I.positiveOracle I.measurable_positiveOracle
  have hc : Measurable (fun p : (PairData d N × Tape) × Tape =>
      (freshProgram A).queryCount I.positiveOracle (dataset p.1,p.2)) :=
    (measurable_parameterCount A.freshDraw A.fresh_measurable (defaultQuery d) 0
      I.positiveOracle I.measurable_positiveOracle).comp ((hdata.comp measurable_fst).prodMk measurable_snd)
  have hcount (data : Dataset d N) :
      (∫⁻ w, (freshProgram A).queryCount I.positiveOracle (data,w) ∂tapeLaw) =
      publicQueryCount T.fresh data I.positiveOracle := by
    simpa only [freshProgram,parameterized_count] using
      queryCount_law T.fresh A.freshDraw A.fresh_measurable A.fresh_law (defaultQuery d) 0 data
        I.positiveOracle I.measurable_positiveOracle
  unfold publicFreshCount
  rw [← observedDataset_originalTrainingLaw A I,
    lintegral_map (measurable_publicQueryCount T.fresh I.positiveOracle I.measurable_positiveOracle) hdata]
  change privateFreshCount A I = ∫⁻ p, publicQueryCount T.fresh (dataset p) I.positiveOracle ∂ν
  simp_rw [← hcount]
  exact lintegral_prod _ hc.aemeasurable

theorem fresh_count_supremum (A : Realization T) {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    privateFreshCountOn A S = publicFreshCountOn T S := by
  unfold privateFreshCountOn publicFreshCountOn
  congr 1
  funext I
  exact fresh_count_law A I.val

end SqrtDiffusion.CurrentMatching.Preprocessing
