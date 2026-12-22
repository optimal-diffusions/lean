import SqrtDiffusion.CurrentMatching.PreprocessingPublicModel
import SqrtDiffusion.CurrentMatching.KernelJointLaw
import DiffusionLower.Revision20261203.PreprocessingExactFloorOriginalProtocol

/-! One offline/fresh seed realization is fixed before the unknown input.
The fresh label is exactly the clean sample vector and completed triples. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203

structure Realization {d N : ℕ} (T : PublicTwoStage d N) where
  offlineDraw : ((PairData d N × History (PositiveQuery d) (Euc d)) × unitInterval) → PositiveQuery d
  offline_measurable : Measurable offlineDraw
  offline_law : ∀ p, (volume : Measure unitInterval).map (fun u => offlineDraw (p,u)) = T.offline p
  freshDraw : ((Dataset d N × History (PositiveQuery d) (Euc d)) × unitInterval) → (Euc d ⊕ PositiveQuery d)
  fresh_measurable : Measurable freshDraw
  fresh_law : ∀ p, (volume : Measure unitInterval).map (fun u => freshDraw (p,u)) = T.fresh p

theorem exists_realization {d N : ℕ} (T : PublicTwoStage d N) : Nonempty (Realization T) := by
  obtain ⟨G,hG,hGlaw⟩ := T.offline.exists_measurable_map_eq_unitInterval
  obtain ⟨F,hF,hFlaw⟩ := exists_policy_randomization T.fresh
  exact ⟨⟨Function.uncurry G,hG,hGlaw,F,hF,hFlaw⟩⟩

def prepProgram {d N : ℕ} {T : PublicTwoStage d N} (A : Realization T) :
    OriginalPrep d N Tape (Triples d N) :=
  parameterizedAlgorithm (offlineAction N (defaultQuery d) 0 A.offlineDraw)
    (measurable_offlineAction N (defaultQuery d) 0 A.offlineDraw A.offline_measurable)
    (defaultQuery d) (fun _ => (defaultQuery d,0))

def freshProgram {d N : ℕ} {T : PublicTwoStage d N} (A : Realization T) :
    OriginalFresh d N (Triples d N) Tape :=
  parameterizedAlgorithm A.freshDraw A.fresh_measurable (defaultQuery d) 0

def observedDataset {d N : ℕ} {T : PublicTwoStage d N} (A : Realization T)
    (f : PositiveQuery d → Euc d) (p : PairData d N × Tape) : Dataset d N :=
  (p.1,(prepProgram A).result f p)

theorem measurable_observedDataset {d N : ℕ} {T : PublicTwoStage d N} (A : Realization T)
    (f : PositiveQuery d → Euc d) (hf : Measurable f) : Measurable (observedDataset A f) :=
  measurable_fst.prodMk ((prepProgram A).measurable_result' hf)

theorem prepProgram_exact_count {d N : ℕ} {T : PublicTwoStage d N} (A : Realization T)
    (f : PositiveQuery d → Euc d) (p : PairData d N × Tape) :
    (prepProgram A).Halts f p ∧ (prepProgram A).queryCount f p = (N:ENNReal) := by
  rcases p with ⟨l,w⟩
  rw [prepProgram,parameterized_halts,parameterized_count]
  have h := offline_fixed_run N (defaultQuery d) 0 A.offlineDraw A.offline_measurable l f w
  exact ⟨h.1,h.2.2.1⟩

theorem observedDataset_law {d N : ℕ} {T : PublicTwoStage d N} (A : Realization T)
    {D δ esc : ℝ} (I : Input d D δ esc) :
    ((trainingLaw N I.prior).prod tapeLaw).map (observedDataset A I.positiveOracle) = publicDatasetLaw T I := by
  have h := parameter_dataset_law (offlineAction N (defaultQuery d) 0 A.offlineDraw)
    (measurable_offlineAction N (defaultQuery d) 0 A.offlineDraw A.offline_measurable)
    (defaultQuery d) (fun _ => (defaultQuery d,0)) I.positiveOracle I.measurable_positiveOracle
    (trainingLaw N I.prior)
  rw [offline_result_kernel N (defaultQuery d) 0 T.offline A.offlineDraw A.offline_measurable A.offline_law
    I.positiveOracle I.measurable_positiveOracle] at h
  exact h

theorem observedDataset_originalTrainingLaw {d N : ℕ} {T : PublicTwoStage d N} (A : Realization T)
    {D δ esc : ℝ} (I : Input d D δ esc) :
    (originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw).map (observedDataset A I.positiveOracle) =
      publicDatasetLaw T I := observedDataset_law A I

theorem freshProgram_conditional_law {d N : ℕ} {T : PublicTwoStage d N} (A : Realization T)
    {D δ esc : ℝ} (I : Input d D δ esc) (data : Dataset d N)
    (ht : freshStoppedKernel T I data Set.univ = 1) :
    tapeLaw.map (fun w => (freshProgram A).result I.positiveOracle (data,w)) =
      conditionalVersion T I data := by
  have hterm : publicOutputProbability T.fresh data I.positiveOracle Set.univ = 1 := by
    rw [← publicOutputLaw_apply T.fresh data I.positiveOracle I.measurable_positiveOracle Set.univ MeasurableSet.univ]
    simpa only [freshStoppedKernel,publicOutputKernel_apply] using ht
  have h := parameterResultKernel_public_of_termination T.fresh A.freshDraw A.fresh_measurable A.fresh_law
    (defaultQuery d) 0 I.positiveOracle I.measurable_positiveOracle data hterm
  rw [parameterResultKernel_apply A.freshDraw A.fresh_measurable (defaultQuery d) 0
    I.positiveOracle I.measurable_positiveOracle data] at h
  have hm := probabilityVersion_eq (freshStoppedKernel T I) (0:Euc d) data ht
  change _ = conditionalVersion T I data
  rw [show conditionalVersion T I data = freshStoppedKernel T I data from hm]
  exact h

end SqrtDiffusion.CurrentMatching.Preprocessing
