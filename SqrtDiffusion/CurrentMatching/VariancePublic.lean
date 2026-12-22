import SqrtDiffusion.CurrentMatching.VarianceInputs
import SqrtDiffusion.CurrentMatching.PreprocessingTransport

/-! The actual sine-frequency lower bound in the literal public
preprocessing model, retaining conditional TV and the same input class S. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.CurrentMatching.VariancePreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript Preprocessing KernelCompiler

theorem public_sine_family_lower {r N : ℕ} {δ esc : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (he : 0<esc) (he1 : esc≤1) (hD : 10*sinePaperM r esc*Real.sqrt δ≤1)
    (hData : (N:ℝ≥0∞)+(N:ℝ≥0∞)≤(2:ℝ≥0∞)^r/4)
    (A : PublicTwoStage (r+1) N) (S : Set (Input (r+1) ((r+1:ℕ):ℝ) δ esc))
    (hFamily : ∀ X : SineBooks r (sinePaperK r esc δ), sinePaperInput hδ he he1 X ∈ S)
    (hTerm : ∀ I∈S, publicTerminates A I)
    (hRisk : ∀ I∈S, publicConditionalLoss false A I≤(1:ℝ)/100) :
    ENNReal.ofReal ((sinePaperK r esc δ:ℝ)/120)≤publicFreshCountOn A S := by
  obtain ⟨R⟩ := exists_realization A
  let P := prepProgram R
  let F := freshProgram R
  let q := publicFreshCountOn A S
  let δ₀ : ℝ≥0 := ⟨δ,hδ.le⟩
  have h := actual_sine_small_smoothing_iid_conditional_lower P F tapeLaw tapeLaw .clean δ₀ hδ hδ1
    he he1 hD (P:=(N:ℝ≥0∞)) (q:=q) hData
  apply h
  · intro X
    let I := sinePaperInput hδ he he1 X
    change (∫⁻ p, P.queryCount I.positiveOracle p
      ∂originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw)≤(N:ℝ≥0∞)
    have hc (p) : P.queryCount I.positiveOracle p=(N:ℝ≥0∞) := (prepProgram_exact_count R _ _).2
    simp_rw [hc]
    simp
  · intro X
    let I := sinePaperInput hδ he he1 X
    change (∫⁻ p, originalFreshCost P F I.positiveOracle p
      ∂(originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw).prod tapeLaw)≤q
    change privateFreshCount R I≤q
    rw [fresh_count_law R I]
    exact le_iSup_of_le ⟨I,hFamily X⟩ le_rfl
  · intro X
    let I := sinePaperInput hδ he he1 X
    change (∫ p, ambientConditionalLoss false P F tapeLaw I p
      ∂originalTrainingLaw (N:=N) .clean δ I.prior tapeLaw)≤(1:ℝ)/100
    rw [conditional_loss_law false R I (hTerm _ (hFamily X))]
    exact hRisk _ (hFamily X)

theorem public_sine_pointwise_lower {r N : ℕ} {δ esc : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    (he : 0<esc) (he1 : esc≤1) (hD : 10*sinePaperM r esc*Real.sqrt δ≤1)
    (hData : (N:ℝ≥0∞)+(N:ℝ≥0∞)≤(2:ℝ≥0∞)^r/4)
    (A : PublicTwoStage (r+1) N) (S : Set (Input (r+1) ((r+1:ℕ):ℝ) δ esc))
    (hClass : allTimePointwiseClass (r+1) ((r+1:ℕ):ℝ) δ esc ⊆ S)
    (hTerm : ∀ I∈S, publicTerminates A I)
    (hRisk : ∀ I∈S, publicConditionalLoss false A I≤(1:ℝ)/100) :
    ENNReal.ofReal ((sinePaperK r esc δ:ℝ)/120)≤publicFreshCountOn A S :=
  public_sine_family_lower hδ hδ1 he he1 hD hData A S
    (fun X => hClass (sine_input_allTime_pointwise hδ he he1 X)) hTerm hRisk

end SqrtDiffusion.CurrentMatching.VariancePreprocessing
