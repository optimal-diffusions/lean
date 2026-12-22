import SqrtDiffusion.CurrentMatching.ExactSignedKernels

/-! A fixed repetition count, selected solely from the absolute box
radius, separates every legal quartet of actual decoded signed targets. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactSigned
open DiffusionLower DiffusionLower.Revision20261203 ExactFiniteTesting ExactPosteriorPair

theorem exists_repetition_quartet_floor {B : ℝ} (hB : 0 < B) :
    ∃ J : ℕ, 0 < J ∧ ∀ {M d : ℕ} [NeZero M]
      (zPlus zMinus : Fin M → Euc d) (j₀ : Fin M × Bool) {δ : ℝ}, 0 < δ →
      (∀ i j, i ≠ j → δ*d ≤ ‖signedLabeledCenter zPlus zMinus i-signedLabeledCenter zPlus zMinus j‖^2) →
      (4*M:ℝ)*Real.exp (-(d:ℝ)/8) ≤ 1/(256*B) →
      ∀ (u : Fin 4 → Euc M), (∀ k i, |u k i| ≤ B) →
      (∀ i k, i ≠ k → (M:ℝ)/64 ≤ ∑ j, |u i j-u k j|) →
      ∀ (Q : Measure (Fin J → Fin M × Bool)) (hQ : IsProbabilityMeasure Q), let := hQ;
        (11:ℝ)/16 ≤ (∑ i, totalVariationDistance (repeatedKernel B zPlus zMinus j₀ δ J (u i)) Q)/4 := by
  obtain ⟨J,hJ,hfloor⟩ := fixed_repetition_common_law_floor (by positivity : 0 < 1/(256*B))
  refine ⟨J,hJ,?_⟩
  intro M d _ zPlus zMinus j₀ δ hδ hSep hNoise u hu hFar Q hQ
  let _ := hQ
  let P := fun i => decodedKernel B zPlus zMinus j₀ δ (u i)
  have hGap (i k : Fin 4) (hik : i ≠ k) : 1/(256*B) ≤ totalVariationDistance (P i) (P k) := by
    simp only [P,decodedKernel_apply]
    exact decoded_gap (NeZero.pos M) hB (u i) (u k) (hu i) (hu k) zPlus zMinus j₀ hδ hSep (hFar i k hik) hNoise
  have h := hfloor P hGap Q hQ
  simpa only [repeatedKernel,powerKernel_apply,P] using h

end SqrtDiffusion.CurrentMatching.ExactSigned
