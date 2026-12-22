import DiffusionLower.CurrentManuscript.PreprocessingPointwisePhysical
import SqrtDiffusion.CurrentMatching.PreprocessingTransport

/-! Literal public two-stage policies satisfy the pointwise preprocessing lower rate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SqrtDiffusion.CurrentMatching.Preprocessing

theorem current_pointwise_public_preprocessing_rate :
    ∃ d₀ : ℕ, ∃ cpre c C : ℝ, 1≤d₀ ∧ 0<cpre ∧ 0<c ∧ 1≤C ∧
      ∀ {d N : ℕ}, d₀≤d → (N:ℝ)≤exp (cpre*d) →
      ∀ {δ esc risk : ℝ}, 0<δ → δ≤1 → 0<esc → esc≤1 → risk≤49/100 →
      ∀ (useH : Bool) (A : PublicTwoStage d N) (S : Set (Input d d δ esc)),
      allTimePointwiseBothScoresClass d d δ esc C ⊆ S →
      (∀ I∈S,publicTerminates A I) →
      (∀ I∈S,publicConditionalLoss useH A I≤risk) →
      ENNReal.ofReal (c*max 1 (sqrt ((d:ℝ)/currentScoreLog esc)))≤publicFreshCountOn A S := by
  obtain ⟨d₀,cpre,c,C,hd₀,hpre,hc,hC,h⟩ := current_pointwise_original_rate
  refine ⟨d₀,cpre,c,C,hd₀,hpre,hc,hC,?_⟩
  intro d N hd hN δ esc risk hδ hδ1 he he1 hrisk useH A S hClass hTerm hRisk
  obtain ⟨P,F,hTransport⟩ := exists_original_transport A
  apply h hd hN P F SqrtDiffusion.CurrentMatching.KernelCompiler.tapeLaw
    SqrtDiffusion.CurrentMatching.KernelCompiler.tapeLaw hδ hδ1 he he1 hrisk
    (fun o s => (hTransport.offline_exact o s).2) useH S (publicFreshCountOn A S) hClass
  · intro I hI
    rw [hTransport.fresh_count I]
    exact le_iSup_of_le ⟨I,hI⟩ le_rfl
  · intro I hI
    rw [hTransport.conditional_loss useH I (hTerm I hI)]
    exact hRisk I hI

end DiffusionLower.CurrentManuscript
