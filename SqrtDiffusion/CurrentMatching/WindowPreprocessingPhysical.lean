import SqrtDiffusion.CurrentMatching.PreprocessingCleanRescaling
import SqrtDiffusion.CurrentMatching.PreprocessingFirstLoss
import SqrtDiffusion.CurrentMatching.WindowPreprocessingScalars

/-! The clean-batch preprocessing bound at arbitrary physical smoothing
variance, with the same input class in stopping, loss and count. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
open DiffusionLower.Cloud.Revised Preprocessing KernelCompiler

theorem public_physical_background_bound {d N : ℕ} (hd : 1≤d)
    {b esc κ τ δ : ℝ} (hb : 0<b) (hb1 : b≤1/2) (he : 0<esc) (he1 : esc≤1) (hκ : 0<κ)
    (hδ : 0<δ) (hδ1 : δ≤1) (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal ((1-exp (-recognitionMissRate*d))*b)≤
      ENNReal.ofReal (windowRate d esc κ)*((N:ℝ≥0∞)+publicFreshCountOn T S)+
      ENNReal.ofReal (2*exp (-(falseHitRate-κ)*d))+
      ENNReal.ofReal τ/(ENNReal.ofReal (1-b))^N := by
  obtain ⟨A⟩ := exists_realization T
  let AP := unitNormalizePrep hδ (prepProgram A)
  let FP := unitNormalizeFresh hδ (freshProgram A)
  let U : Set (Input d d 1 esc) := {I | unitDilationInput hd hδ hδ1 I∈S}
  have hOff (f : PositiveQuery d → Euc d) (p : PairData d N × Tape) :
      AP.queryCount f p=(N:ℝ≥0∞) := by
    dsimp only [AP]
    rw [unitNormalizePrep,pullbackAlgorithmSeed_count,undilateAlgorithm_count]
    exact (prepProgram_exact_count A _ _).2
  have hOffAS (f : PositiveQuery d → Euc d) (p : PairData d N × Tape) : AP.Halts f p := by
    by_contra h
    have H := hOff f p
    rw [AP.queryCount_eq_top_of_not_halts h] at H
    exact ENNReal.natCast_ne_top N H.symm
  have hFresh (I : Input d d 1 esc) (hI : I∈U) :
      programFreshTerminates AP FP tapeLaw tapeLaw I :=
    (unitNormalize_public_termination A hd hδ hδ1 I).2 (hTerm _ hI)
  apply current_combined_background_bound (firstProgram AP FP) (tapeLaw.prod tapeLaw)
    hd hb hb1 he he1 hκ ((N:ℝ≥0∞)+publicFreshCountOn T S) U
  · intro I hI
    exact hClass (unitDilationInput_allTimePointwise hd hδ hδ1 I hI)
  · intro I hI
    exact firstProgram_halts_ae AP FP (trainingLaw N I.prior) tapeLaw tapeLaw
      I.positiveOracle I.measurable_positiveOracle (hOffAS _) (hFresh I hI)
  · intro I hI
    rw [firstProgram_expected_count AP FP _ _ _ _ I.measurable_positiveOracle (hOff _)]
    have hCost := unitNormalize_public_cost A hd hδ hδ1 I
    change (∫⁻ p, originalFreshCost AP FP I.positiveOracle p
      ∂((trainingLaw N I.prior).prod tapeLaw).prod tapeLaw)=
        publicFreshCount T (unitDilationInput hd hδ hδ1 I) at hCost
    rw [hCost]
    apply add_le_add le_rfl
    exact le_iSup (fun J : S => publicFreshCount T J.val) ⟨_,hI⟩
  · intro I hI
    rw [firstProgram_clean_loss AP FP tapeLaw tapeLaw I (hOffAS _) (hFresh I hI),
      unitNormalize_clean_loss_integral hd hδ hδ1 (prepProgram A) (freshProgram A) tapeLaw tapeLaw I false,
      clean_loss_law false A _ (hTerm _ hI)]
    exact hRisk _ hI

theorem physical_positive_part_bound {d N : ℕ} (hd : 1≤d)
    {b esc κ τ δ : ℝ} (hb : 0<b) (hb1 : b≤1/2) (he : 0<esc) (he1 : esc≤1) (hκ : 0<κ)
    (hδ : 0<δ) (hδ1 : δ≤1) (hτ : 0≤τ) (T : PublicTwoStage d N) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (max ((1-exp (-recognitionMissRate*d))*b-τ/(1-b)^N-
      2*exp (-(falseHitRate-κ)*d)) 0/windowRate d esc κ)≤(N:ℝ≥0∞)+publicFreshCountOn T S := by
  apply invert_background_ledger (N:=N) (rate:=windowRate d esc κ)
    (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by
      have hc := recognitionMissRate_nonneg
      have hd0 := Nat.cast_nonneg (α:=ℝ) d
      nlinarith))) hb.le)
    (windowRate_pos hd he he1 hκ) (by positivity) hτ (by linarith)
  exact public_physical_background_bound hd hb hb1 he he1 hκ hδ hδ1 T S hClass hTerm hRisk

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
