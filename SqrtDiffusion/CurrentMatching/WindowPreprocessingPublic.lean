import SqrtDiffusion.CurrentMatching.PreprocessingFirstPublic

/-! Literal public two-stage all-background ledger at terminal variance one.
The risk conditions only on the clean batch, before distance is evaluated. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
open DiffusionLower.Cloud.Revised Preprocessing
open KernelCompiler

theorem public_unit_background_bound {d N : ℕ} (hd : 1≤d)
    {b esc κ τ : ℝ} (hb : 0<b) (hb1 : b≤1/2) (he : 0<esc) (he1 : esc≤1) (hκ : 0<κ)
    (T : PublicTwoStage d N) (S : Set (Input d d 1 esc))
    (hClass : allTimePointwiseClass d d 1 esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal ((1-Real.exp (-recognitionMissRate*d))*b)≤
      ENNReal.ofReal ((1+1024*(Real.log 2+2)/κ)*Real.sqrt (currentScoreLog esc/d))*
        ((N:ℝ≥0∞)+publicFreshCountOn T S)+
      ENNReal.ofReal (2*Real.exp (-(falseHitRate-κ)*d))+
      ENNReal.ofReal τ/(ENNReal.ofReal (1-b))^N := by
  obtain ⟨A⟩ := exists_realization T
  apply current_combined_background_bound (firstProgram (prepProgram A) (freshProgram A))
    (tapeLaw.prod tapeLaw) hd hb hb1 he he1 hκ ((N:ℝ≥0∞)+publicFreshCountOn T S) S hClass
  · intro I hI
    exact public_first_terminates A I (hTerm I hI)
  · intro I hI
    rw [public_first_count A I]
    apply add_le_add le_rfl
    exact le_iSup (fun J : S => publicFreshCount T J.val) ⟨I,hI⟩
  · intro I hI
    rw [public_first_clean_loss A I (hTerm I hI)]
    exact hRisk I hI

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
