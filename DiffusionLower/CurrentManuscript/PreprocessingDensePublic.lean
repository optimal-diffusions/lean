import DiffusionLower.CurrentManuscript.PreprocessingDenseAllDimensions
import SqrtDiffusion.CurrentMatching.PreprocessingTransport

/-! Literal public request/history kernels satisfy the current dense preprocessing rate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 SqrtDiffusion.CurrentMatching.Preprocessing

theorem current_dense_public_preprocessing_rate :
    ∃ d₀ : ℕ, ∃ cpre c C : ℝ, 256≤d₀ ∧ 0<cpre ∧ 0<c ∧ 258≤C ∧
      ∀ {d N : ℕ}, d₀≤d → (N:ℝ)≤exp (cpre*d) →
      ∀ {δ esc eps : ℝ}, 0<δ → δ≤1 → 0<eps → eps≤1/10 →
      ∀ (A : PublicTwoStage d N) (S : Set (Input d d δ esc)),
      allTimeBothScoresClass d d δ esc C ⊆ S →
      (∀ I∈S, publicTerminates A I) →
      (∀ I∈S, publicConditionalLoss true A I≤eps) →
      ENNReal.ofReal (c*max 1 ((d:ℝ)*esc^2/eps^2))≤publicFreshCountOn A S := by
  obtain ⟨d₀,cpre,c,C,hd₀,hpre,hc,hC,h⟩ := current_dense_original_rate
  refine ⟨d₀,cpre,c,C,hd₀,hpre,hc,hC,?_⟩
  intro d N hd hN δ esc eps hδ hδ1 heps heps1 A S hClass hTerm hRisk
  obtain ⟨P,F,hTransport⟩ := exists_original_transport A
  apply h hd hN P F SqrtDiffusion.CurrentMatching.KernelCompiler.tapeLaw SqrtDiffusion.CurrentMatching.KernelCompiler.tapeLaw
    hδ hδ1 heps heps1 (fun o s => (hTransport.offline_exact o s).2) S (publicFreshCountOn A S) hClass
  · intro I hI
    rw [hTransport.fresh_count I]
    exact le_iSup_of_le ⟨I,hI⟩ le_rfl
  · intro I hI
    rw [hTransport.conditional_loss true I (hTerm I hI)]
    exact hRisk I hI

end DiffusionLower.CurrentManuscript
