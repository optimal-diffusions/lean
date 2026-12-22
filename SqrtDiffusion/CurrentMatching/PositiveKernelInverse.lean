import SqrtDiffusion.CurrentMatching.PositiveKernelModel
import SqrtDiffusion.CurrentMatching.ReusedSeedOutput

/-! The explicit positive-query converse: any standard-Borel private seed,
including a seed reused across calls, gives one original public policy with
the same stopped laws and worst-case counts on every chosen input subclass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching.KernelCompiler SqrtDiffusion.CurrentMatching.SeedDisintegration
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {d : ℕ}

def ofAlgorithm (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Policy d :=
  algorithmPolicy A μ ⟨(1,0),by norm_num⟩ 0

instance (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] : IsMarkovKernel (ofAlgorithm A μ) := by
  unfold ofAlgorithm
  infer_instance

theorem ofAlgorithm_countOn (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    countOn (ofAlgorithm A μ) S = positiveCountOn A μ S := by
  unfold countOn positiveCountOn
  congr 1
  funext I
  exact (algorithm_count_law A μ ⟨(1,0),by norm_num⟩ 0 I.val.positiveOracle
    I.val.measurable_positiveOracle).symm

theorem ofAlgorithm_terminatesOn (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (S : Set (Input d D δ esc)) :
    terminatesOn (ofAlgorithm A μ) S ↔ positiveTerminatesOn A μ S := by
  unfold terminatesOn positiveTerminatesOn
  apply forall_congr'
  intro I
  rw [← mem_ae_iff]
  exact algorithm_public_termination_iff A μ ⟨(1,0),by norm_num⟩ 0 I.val.positiveOracle
    I.val.measurable_positiveOracle

theorem ofAlgorithm_output (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (S : Set (Input d D δ esc))
    (hterm : positiveTerminatesOn A μ S) (I : S) :
    output (ofAlgorithm A μ) I.val = positiveOutput A μ I.val := by
  exact (algorithm_output_law A μ ⟨(1,0),by norm_num⟩ 0 I.val.positiveOracle
    I.val.measurable_positiveOracle (mem_ae_iff.mpr (hterm I))).symm

theorem ofAlgorithm_risks (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D δ esc : ℝ} (S : Set (Input d D δ esc))
    (hterm : positiveTerminatesOn A μ S) :
    tvOn (ofAlgorithm A μ) S ((ofAlgorithm_terminatesOn A μ S).mpr hterm) = positiveTVOn A μ S ∧
      squaredHellingerOn (ofAlgorithm A μ) S ((ofAlgorithm_terminatesOn A μ S).mpr hterm) =
        positiveSquaredHellingerOn A μ S := by
  constructor
  · unfold tvOn positiveTVOn
    congr 1
    funext I
    simp only [ofAlgorithm_output A μ S hterm I]
  · unfold squaredHellingerOn positiveSquaredHellingerOn
    congr 1
    funext I
    simp only [ofAlgorithm_output A μ S hterm I]

end DiffusionLower.CurrentManuscript.PublicPolicy
