import SqrtDiffusion.CurrentMatching.ExactUnitFloor
import SqrtDiffusion.CurrentMatching.PreprocessingPublicRescaling

/-! Literal public history-kernel exact-score preprocessing lower bound.
Only everywhere exact positive-time scores are used in the class inclusion. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactModel
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript Preprocessing KernelCompiler

theorem exists_public_exact_score_floor :
    ∃ cpre : ℝ, 0<cpre ∧ ∃ dex : ℕ, ∀ {d N : ℕ}, dex≤d → (N:ℝ)≤Real.exp (cpre*d) →
      ∀ {δ esc C : ℝ}, 0<δ → δ≤1 → 1≤C →
      ∀ (A : PublicTwoStage d N) (S : Set (Input d d δ esc)),
      exactBothClass d d δ esc C ⊆ S →
      (∀ I∈S, publicTerminates A I) →
      (∀ I∈S, publicConditionalLoss false A I≤(49:ℝ)/100) →
      ENNReal.ofReal ((1:ℝ)/8)≤publicFreshCountOn A S := by
  obtain ⟨c,hc,d₀,hUnit⟩ := ExactProduct.exists_unit_original_floor
  refine ⟨c,hc,max d₀ 1,?_⟩
  intro d N hd hN δ esc C hδ hδ1 hC A S hClass hTerm hRisk
  have hd1 : 1≤d := (le_max_right _ _).trans hd
  have hd₀ : d₀≤d := (le_max_left _ _).trans hd
  obtain ⟨R⟩ := exists_realization A
  let P := unitNormalizePrep hδ (prepProgram R)
  let F := unitNormalizeFresh hδ (freshProgram R)
  let q := publicFreshCountOn A S
  refine hUnit hd₀ hN P F tapeLaw tapeLaw (esc:=esc) hC ?_ q ?_ ?_
  · intro o s
    dsimp [P]
    rw [unitNormalizePrep,pullbackAlgorithmSeed_count,undilateAlgorithm_count]
    exact (prepProgram_exact_count R _ _).2
  · intro I hI
    change (∫⁻ p, originalFreshCost (unitNormalizePrep hδ (prepProgram R))
      (unitNormalizeFresh hδ (freshProgram R)) I.positiveOracle p
      ∂(originalTrainingLaw (N:=N) .clean 1 I.prior tapeLaw).prod tapeLaw)≤q
    rw [unitNormalize_public_cost R hd1 hδ hδ1 I]
    have hmem := hClass (dilation_exactBoth hd1 hδ hδ1 I hI)
    exact le_iSup_of_le ⟨unitDilationInput hd1 hδ hδ1 I,hmem⟩ le_rfl
  · intro I hI
    have hmem := hClass (dilation_exactBoth hd1 hδ hδ1 I hI)
    change (∫ p, ambientConditionalLoss false (unitNormalizePrep hδ (prepProgram R))
      (unitNormalizeFresh hδ (freshProgram R)) tapeLaw I p
      ∂originalTrainingLaw (N:=N) .clean 1 I.prior tapeLaw)≤(49:ℝ)/100
    rw [unitNormalize_public_loss R hd1 hδ hδ1 I (hTerm _ hmem) false]
    exact hRisk _ hmem

end SqrtDiffusion.CurrentMatching.ExactModel
