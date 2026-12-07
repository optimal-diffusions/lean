import SqrtDiffusion.Algorithm.DigestionNativePaperUpper

/-! The Hellinger statement of Theorem 1.1 in the December 4, 2026
upper-bound paper, for the literal right-cell Algorithm 6.2. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Diffusion SqrtDiffusion.Digestion
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
open SqrtDiffusion.Algorithm.Digestion

namespace SqrtDiffusion.Published20261204
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Source-facing specialization at the exact intrinsic dimension (2.6).
The configurable right-cell theorem also accepts a supplied upper bound. -/
theorem published_theorem_1_1 :
    ∃ (table : FixedTableConstants) (Cstar : ℝ), 0 < Cstar ∧
      ∀ (d : ℕ), 1 ≤ d →
      ∀ (prior : Measure (V[d])) [IsProbabilityMeasure prior],
      (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ) →
      ∀ (ε δ η εsc : ℝ), 0 < ε → ε < 1 → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 → 0 ≤ εsc →
      ∀ (score : ℝ → V[d] → V[d]) (_hs : Measurable (Function.uncurry score)),
      HeatScoreRisk prior δ score εsc →
      let p := table.install Cstar (intrinsic prior δ) ε δ η
      let c := p.config d
      ∃ (hab : c.a < c.b) (hN : 0 < p.gridCount d) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m),
        let S := c.nativeCountedSamplerRight d (p.gridCount d) (p.scaleCount d) (p.selectorCount d)
          hab hN hm hr
        let : IsProbabilityMeasure (S.outputLaw score) := S.outputProbability score _hs
        (∀ w y tr, Replies (S.program w) y tr →
          (tr.length:ℝ) ≤ (Real.sqrt p.ds+η*p.ds)*(p.ell d)^6 ∧
          ∀ e ∈ tr, δ ≤ e.1.variance) ∧
        squaredHellinger (gaussianVarianceTarget prior δ) (S.outputLaw score) ≤
          ε^2+(εsc/Real.sqrt η*(p.ell d)^3)^2 ∧
        Real.sqrt (squaredHellinger (gaussianVarianceTarget prior δ) (S.outputLaw score)) ≤
          ε+εsc/Real.sqrt η*(p.ell d)^3 ∧
        totalVariationDistance (S.outputLaw score) (gaussianVarianceTarget prior δ) ≤
          ε+εsc/Real.sqrt η*(p.ell d)^3 := by
  obtain ⟨table,Cstar,hC,h⟩ := paper_revised_counted_sampler_Hellinger
  refine ⟨table,Cstar,hC,?_⟩
  intro d hd prior _ hMom ε δ η εsc hε hε1 hδ hδ1 hη hη1 hsc score hs hRisk
  exact h d hd prior hMom ε δ η εsc hε hε1 hδ hδ1 hη hη1 hsc
    (intrinsic prior δ) le_rfl (intrinsic_le_ambient hd prior δ) score hs hRisk

export SqrtDiffusion.Algorithm.Digestion (paper_revised_counted_sampler_Hellinger)
end SqrtDiffusion.Published20261204
