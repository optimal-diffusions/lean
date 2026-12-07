import SqrtDiffusion.Algorithm.Execution.InitializationBudget
import SqrtDiffusion.Probability.EntropyDistance

/-! # The initialization round of `thm:main`

`top_down_proof.tex`, Section 4.4, paragraph *The local errors are small*: the initialization contributes
`𝖧²(q_{u_min}, 𝒩(0, I_d)) ≤ KL(q_{u_min} ‖ 𝒩(0, I_d)) ≤ 𝔼|X₀|²/(2T) ≤ ξ²/(2 C_T W)`
(round `0` of the recorded history, the field `MainClaims.init`).  The Kullback-Leibler bound is the existing
`Execution.klDiv_initialization_le` (convexity of KL for the mixture `q_{u_min} = law(X₀/√T + G)`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SqrtDiffusion.Algorithm.V3Comparison

open SqrtDiffusion.Parameters SqrtDiffusion.Algorithm

/-- `𝖧²(q_{u_min}, 𝒩(0, I_d)) ≤ ξ²/(2 C_T W)`. -/
theorem init_hellinger_le (p : Common)
    (μ : Measure (EuclideanSpace ℝ (Fin p.problem.d))) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hm : ∫ x, ‖x‖ ^ 2 ∂μ ≤ (p.problem.d : ℝ)) :
    squaredHellinger (Channel.outputLaw μ p.uMin)
        (stdGaussian (EuclideanSpace ℝ (Fin p.problem.d))) ≤
      p.problem.xi ^ 2 / (2 * p.constants.CT * (p.W : ℝ)) := by
  have hKL := Execution.klDiv_initialization_le p μ hμ hm
  have h := ofReal_squaredHellinger_le_klDiv (Channel.outputLaw μ p.uMin)
    (stdGaussian (EuclideanSpace ℝ (Fin p.problem.d)))
  have h2 := h.trans hKL
  rw [ENNReal.ofReal_le_ofReal_iff p.initializationBudget_pos.le] at h2
  rwa [p.initializationBudget_eq] at h2

end SqrtDiffusion.Algorithm.V3Comparison
