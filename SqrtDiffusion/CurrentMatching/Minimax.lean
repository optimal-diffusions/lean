import SqrtDiffusion.CurrentMatching.PositiveKernelModel

/-! The manuscript's minimax expected query count in the literal public
positive-history model. The same class supplies accuracy, halt, and count. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion

abbrev MarkovPolicy (d : ℕ) := {κ : Policy d // IsMarkovKernel κ}

def count {d : ℕ} {D δ esc : ℝ} (K : MarkovPolicy d) (S : Set (Input d D δ esc)) : ℝ≥0∞ :=
  letI := K.property
  countOn K.val S

structure Feasible {d : ℕ} {D δ esc : ℝ} (K : MarkovPolicy d) (ε : ℝ)
    (S : Set (Input d D δ esc)) : Prop where
  terminates : letI := K.property
    terminatesOn K.val S
  accuracy : letI := K.property
    ∀ I : S, letI := output_probability K.val I.val (terminates I)
      Real.sqrt (squaredHellinger I.val.target (output K.val I.val)) ≤ ε

/-- An empty feasible family has value infinity. An upper bound must supply
a concrete feasible policy; termination is not dropped from the infimum. -/
def queryComplexity {d : ℕ} {D δ esc : ℝ} (ε : ℝ) (S : Set (Input d D δ esc)) : ℝ≥0∞ :=
  ⨅ K : MarkovPolicy d, ⨅ _ : Feasible K ε S, count K S

def ambientQueryComplexity (d : ℕ) (δ esc ε : ℝ) : ℝ≥0∞ :=
  queryComplexity ε (allTimeScoreClass d d δ esc)

theorem queryComplexity_le_count {d : ℕ} {D δ esc ε : ℝ}
    (S : Set (Input d D δ esc)) (K : MarkovPolicy d) (hK : Feasible K ε S) :
    queryComplexity ε S ≤ count K S :=
  (iInf_le _ K).trans (iInf_le _ hK)

theorem le_queryComplexity {d : ℕ} {D δ esc ε : ℝ}
    (S : Set (Input d D δ esc)) (q : ℝ≥0∞)
    (h : ∀ K : MarkovPolicy d, Feasible K ε S → q ≤ count K S) :
    q ≤ queryComplexity ε S :=
  le_iInf fun K => le_iInf fun hK => h K hK

end DiffusionLower.CurrentManuscript.PublicPolicy
