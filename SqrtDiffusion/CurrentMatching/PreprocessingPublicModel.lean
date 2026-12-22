import SqrtDiffusion.CurrentMatching.PositiveKernelModel
import SqrtDiffusion.CurrentMatching.PreprocessingOfflineLaw
import SqrtDiffusion.CurrentMatching.KernelProbabilityVersion
import DiffusionLower.Revision20261203.PreprocessingAmbientActualConditional

/-! The literal two-stage public model: clean samples, exactly N stored
positive-time query/reply triples, then an independently randomized fresh
history policy. The offline tape is absent from the fresh public data. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.CurrentManuscript.PublicPolicy
open DiffusionLower.Revision20261203

abbrev Triples (d N : ℕ) := Saved N (PositiveQuery d) (Euc d)
abbrev Dataset (d N : ℕ) := PairData d N × Triples d N

instance triplesAction_standardBorel (d N : ℕ) : StandardBorelSpace (Triples d N ⊕ PositiveQuery d) :=
  standardBorel_sum

structure PublicTwoStage (d N : ℕ) where
  offline : Kernel (PairData d N × History (PositiveQuery d) (Euc d)) (PositiveQuery d)
  fresh : Kernel (Dataset d N × History (PositiveQuery d) (Euc d)) (Euc d ⊕ PositiveQuery d)
  offline_markov : IsMarkovKernel offline
  fresh_markov : IsMarkovKernel fresh

attribute [instance] PublicTwoStage.offline_markov PublicTwoStage.fresh_markov

def defaultQuery (d : ℕ) : PositiveQuery d := ⟨(1,0),by norm_num⟩

def publicDatasetLaw {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ} (I : Input d D δ esc) :
    Measure (Dataset d N) :=
  (trainingLaw N I.prior).compProd
    (publicSavedKernel N (defaultQuery d) 0 T.offline I.positiveOracle I.measurable_positiveOracle)

instance publicDatasetLaw_probability {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ}
    (I : Input d D δ esc) : IsProbabilityMeasure (publicDatasetLaw T I) := by
  unfold publicDatasetLaw
  infer_instance

def freshStoppedKernel {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ} (I : Input d D δ esc) :
    Kernel (Dataset d N) (Euc d) := publicOutputKernel T.fresh I.positiveOracle I.measurable_positiveOracle

def publicTerminates {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ} (I : Input d D δ esc) : Prop :=
  ∀ᵐ data ∂publicDatasetLaw T I, freshStoppedKernel T I data Set.univ = 1

/-- A measurable probability-law version only for evaluating conditional loss.
Under the required public termination promise it agrees a.e. with the true
stopped kernel. Nontermination is still represented by the latter's missing mass. -/
def conditionalVersion {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ} (I : Input d D δ esc) :
    Kernel (Dataset d N) (Euc d) := probabilityVersion (freshStoppedKernel T I) 0

instance conditionalVersion_markov {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ}
    (I : Input d D δ esc) : IsMarkovKernel (conditionalVersion T I) := by
  unfold conditionalVersion
  infer_instance

theorem conditionalVersion_ae {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ}
    (I : Input d D δ esc) (ht : publicTerminates T I) :
    (fun data => conditionalVersion T I data) =ᵐ[publicDatasetLaw T I] freshStoppedKernel T I :=
  probabilityVersion_ae _ 0 _ ht

def publicFreshCount {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ} (I : Input d D δ esc) : ℝ≥0∞ :=
  ∫⁻ data, publicQueryCount T.fresh data I.positiveOracle ∂publicDatasetLaw T I

def publicFreshCountOn {d N : ℕ} (T : PublicTwoStage d N) {D δ esc : ℝ}
    (S : Set (Input d D δ esc)) : ℝ≥0∞ := ⨆ I : S, publicFreshCount T I.val

def publicConditionalLoss {d N : ℕ} (useH : Bool) (T : PublicTwoStage d N) {D δ esc : ℝ}
    (I : Input d D δ esc) : ℝ :=
  ∫ data, if useH then Real.sqrt (squaredHellinger I.target (conditionalVersion T I data))
    else totalVariationDistance I.target (conditionalVersion T I data) ∂publicDatasetLaw T I

end SqrtDiffusion.CurrentMatching.Preprocessing
