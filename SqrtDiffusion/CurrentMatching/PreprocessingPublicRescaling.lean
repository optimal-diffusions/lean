import SqrtDiffusion.CurrentMatching.PreprocessingRescalingTermination
import DiffusionLower.CurrentManuscript.Dilation

/-! The public physical sampler's unit-coordinate realization preserves
conditional losses, a.s. stopping and fresh cost on exactly the chosen class.
The retained physical triples are an invertible known rescaling of the unit
triples; no new private information is added to the fresh label. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler DiffusionLower DiffusionLower.Revision20261203
variable {d N : ℕ} {T : PublicTwoStage d N} {δ esc : ℝ}

theorem unitNormalize_public_cost (A : Realization T) (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (I : Input d d 1 esc) :
    (∫⁻ p, originalFreshCost (unitNormalizePrep hδ (prepProgram A)) (unitNormalizeFresh hδ (freshProgram A))
      I.positiveOracle p ∂(originalTrainingLaw (N:=N) .clean 1 I.prior tapeLaw).prod tapeLaw) =
        publicFreshCount T (unitDilationInput hd hδ hδ1 I) :=
  (unitNormalize_fresh_cost_integral hd hδ hδ1 (prepProgram A) (freshProgram A) tapeLaw tapeLaw I).trans
    (fresh_count_law A (unitDilationInput hd hδ hδ1 I))

theorem unitNormalize_public_loss (A : Realization T) (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (I : Input d d 1 esc) (ht : publicTerminates T (unitDilationInput hd hδ hδ1 I)) (useH : Bool) :
    (∫ p, ambientConditionalLoss useH (unitNormalizePrep hδ (prepProgram A))
      (unitNormalizeFresh hδ (freshProgram A)) tapeLaw I p
      ∂originalTrainingLaw (N:=N) .clean 1 I.prior tapeLaw) =
        publicConditionalLoss useH T (unitDilationInput hd hδ hδ1 I) :=
  (unitNormalize_conditional_loss_integral hd hδ hδ1 (prepProgram A) (freshProgram A) tapeLaw tapeLaw I useH).trans
    (conditional_loss_law useH A (unitDilationInput hd hδ hδ1 I) ht)

theorem unitNormalize_public_termination (A : Realization T) (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (I : Input d d 1 esc) :
    programFreshTerminates (unitNormalizePrep hδ (prepProgram A)) (unitNormalizeFresh hδ (freshProgram A))
      tapeLaw tapeLaw I ↔ publicTerminates T (unitDilationInput hd hδ hδ1 I) :=
  (unitNormalize_fresh_termination hd hδ hδ1 (prepProgram A) (freshProgram A) tapeLaw tapeLaw I).trans
    (fresh_termination_law A (unitDilationInput hd hδ hδ1 I)).symm

theorem unitNormalize_public_count_on (A : Realization T) (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (U : Set (Input d d 1 esc)) (S : Set (Input d d δ esc))
    (hmem : ∀ I : U, unitDilationInput hd hδ hδ1 I.val ∈ S) :
    (⨆ I : U, ∫⁻ p, originalFreshCost (unitNormalizePrep hδ (prepProgram A))
      (unitNormalizeFresh hδ (freshProgram A)) I.val.positiveOracle p
      ∂(originalTrainingLaw (N:=N) .clean 1 I.val.prior tapeLaw).prod tapeLaw) ≤ publicFreshCountOn T S := by
  apply iSup_le
  intro I
  rw [unitNormalize_public_cost A hd hδ hδ1 I.val]
  exact le_iSup_of_le ⟨unitDilationInput hd hδ hδ1 I.val,hmem I⟩ le_rfl

end SqrtDiffusion.CurrentMatching.Preprocessing
