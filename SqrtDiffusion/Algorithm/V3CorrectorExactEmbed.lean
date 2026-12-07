import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Two elementary measurable embeddings

Used to rewrite the Hellinger distance of Claim A in physical coordinates: the constant coordinate `T` is
inserted by `constPairEmbedding`, and the affine return `y ↦ g(ℓ) + c y` is inverted by `affineReturnEquiv`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory Set

universe u v
variable {H : Type v} [MeasurableSpace H] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem measurableEmbedding_constPair (T : ℝ) :
    MeasurableEmbedding (fun q : H × E => ((q.1, T), q.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1.1 hab.2
  · exact (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  · intro A hA
    have : (fun q : H × E => ((q.1, T), q.2)) '' A =
        (fun v : (H × ℝ) × E => (v.1.1, v.2)) ⁻¹' A ∩ {v : (H × ℝ) × E | v.1.2 = T} := by
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq, rfl⟩
      · rintro ⟨hv, hT⟩
        refine ⟨(v.1.1, v.2), hv, ?_⟩
        exact Prod.ext (Prod.ext rfl hT.symm) rfl
    rw [this]
    exact (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hA).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const)

/-- The affine return `y ↦ g(ℓ) + c y` on `(label, time, value)` triples as a measurable equivalence. -/
def affineReturnEquiv (g : H → E) (hg : Measurable g) (c : ℝ) (hc : c ≠ 0) :
    ((H × ℝ) × E) ≃ᵐ ((H × ℝ) × E) where
  toFun v := (v.1, g v.1.1 + c • v.2)
  invFun v := (v.1, c⁻¹ • (v.2 - g v.1.1))
  left_inv v := by
    refine Prod.ext rfl ?_
    simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv v := by
    refine Prod.ext rfl ?_
    simp [smul_smul, mul_inv_cancel₀ hc]
  measurable_toFun :=
    measurable_fst.prodMk ((hg.comp (measurable_fst.comp measurable_fst)).add
      (measurable_snd.const_smul c))
  measurable_invFun :=
    measurable_fst.prodMk (((measurable_snd).sub (hg.comp (measurable_fst.comp measurable_fst))).const_smul c⁻¹)

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
