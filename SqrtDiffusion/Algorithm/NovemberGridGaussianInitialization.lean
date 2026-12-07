import SqrtDiffusion.Algorithm.NovemberGridAnalyticPanelInput
import SqrtDiffusion.Channel.NovemberGaussianInitialization

/-! Plug the actual standard Gaussian initializer into the November analytic
comparison grid. This is the numerical initializer input of the existing
history comparison, not an alternative history theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The comparison run starts from the particular channel law at the left
endpoint, not from an independently postulated initializer. -/
theorem analyticPanelGrid_initialMarginal (prior : Measure E) [IsProbabilityMeasure prior]
    {d η a b : ℝ} (hd : 0 ≤ d)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal d)
    (hη : 0 ≤ η) (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    initialMarginal (analyticPanelGridLaw prior hd hm hη hab N) = Channel.outputLaw prior a := by
  unfold initialMarginal
  rw [analyticPanelGrid_marginal prior hd hm hη hab hN 0,uniformClock_start]

/-- Positivity of the actual schedule horizon with `C_T=1` (even with the
weaker accuracy range `ξ<1`). -/
theorem paper_initialClock_lt_terminalClock {d δ ξ : ℝ}
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hξ : 0 < ξ) (hξ₁ : ξ < 1) :
    -(1/2:ℝ)*Real.log (d/ξ^2) < -(1/2:ℝ)*Real.log δ := by
  have hξsq : 0 < ξ^2 := by positivity
  have hξsq₁ : ξ^2 < 1 := by nlinarith only [mul_lt_mul_of_pos_right hξ₁ hξ,hξ₁]
  have hT : 1 < d/ξ^2 := (lt_div_iff₀ hξsq).mpr (by linarith only [hd,hξsq₁])
  have hlog := Real.log_lt_log hδ (hδ₁.trans_lt hT)
  linarith only [hlog]

/-- With the paper's actual starting variance `d/ξ²` (`C_T=1`), the
coefficient-four initialization term in the checked history comparison
is at most `ξ²`. This is the exact grid marginal on the comparison side
and the actual standard Gaussian on the implementation side. -/
theorem four_mul_squaredHellinger_analyticPanelGrid_paper_initial_le (prior : Measure E)
    [IsProbabilityMeasure prior] {d η ξ b : ℝ} (hd : 0 < d) (hξ : 0 < ξ)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal d)
    (hη : 0 ≤ η) (hab : -(1/2:ℝ)*Real.log (d/ξ^2) ≤ b) {N : ℕ} (hN : 0 < N) :
    4*squaredHellinger (initialMarginal (analyticPanelGridLaw prior hd.le hm hη hab N))
      (stdGaussian E) ≤ ξ^2 := by
  have hChannel : squaredHellinger (Channel.outputLaw prior (-(1/2:ℝ)*Real.log (d/ξ^2)))
      (stdGaussian E) ≤ ξ^2/4 := by
    simpa only [one_mul, mul_one] using
      Channel.squaredHellinger_paper_initial_stdGaussian_le prior hd (by norm_num : (0:ℝ)<1) hξ hm
  have hGrid : squaredHellinger (initialMarginal (analyticPanelGridLaw prior hd.le hm hη hab N))
      (stdGaussian E) ≤ ξ^2/4 := by
    simpa only [analyticPanelGrid_initialMarginal prior hd.le hm hη hab hN] using hChannel
  linarith only [hGrid]

end SqrtDiffusion.NovemberGridPadding.SinglePath
