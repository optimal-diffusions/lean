import SqrtDiffusion.Algorithm.NovemberGridProbeLogMoments
import SqrtDiffusion.Algorithm.NovemberGridProbeEmpiricalRMS
import SqrtDiffusion.Algorithm.NovemberGridSelectorResidualTail

/-! The actual centered probe residual satisfies the desired independent
array bound at the shared maximum-order radius. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Tests
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Fixed-start analytic RMS without replacing the independent bank by a
single highest-order Markov test. -/
theorem oneSidedResidual_bankTail_of_shared_radius {q : ℕ} (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (s a k c K C₀ rate D T : ℝ) (z anchor : E)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hk : 2 ≤ k) (hc : 0 < c)
    (hrate : 0 ≤ rate) (hD : 1 ≤ D) (hK : 1 ≤ K) (hKD : K ≤ C₀*D)
    (hMeas : Measurable (normalizedCovarianceProbeError prior s a z anchor))
    (hExpInt : Integrable (fun x => Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)))
      (Channel.posterior prior s z))
    (hExp : (∫ x, Real.exp (c*eulerTiltStatistic
      (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x))
      ∂Channel.posterior prior s z) ≤ Real.exp K) :
    let R := conditioningChosenRadius c C₀ rate D k a
    let F := Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))
    let CBank := (Real.log 5+1)/(Real.log 2/4)
    let A := Real.sqrt (2*k*CBank)
    a*k*R^2 ≤ 1/32 → a*k^2 ≤ c/8 →
    ‖anchor-Channel.posteriorMean prior s z‖ ≤ R →
    72*Real.sqrt a*R*A ≤ 1/8 → Real.exp (-rate*k)*A ≤ T/3 →
    probeLaw (ι := ι) q {g | F/8+T/3 < rootMeanSquare q
      (fun j (v : Fin q → E) => normalizedCovarianceProbeError prior s a z anchor (v j)) g} ≤
      (q:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^k)+ENNReal.ofReal (Real.exp (-(q:ℝ))) := by
  dsimp only
  intro hPrecR hPrecGauss hAnchor hSlope hTail
  let R := conditioningChosenRadius c C₀ rate D k a
  let F := Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))
  let e := normalizedCovarianceProbeError prior s a z anchor
  let A := Real.sqrt (2*k*((Real.log 5+1)/(Real.log 2/4)))
  let B := 72*Real.sqrt a*R*F+Real.exp (-rate*k)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hB : 0 < B := by unfold B; positivity
  have hlp (p : ℝ) (hp : p ∈ Icc 2 k) :
      eLpNorm e (ENNReal.ofReal p) (stdGaussian E) ≤ ENNReal.ofReal (B*p) := by
    have he₀ := normalizedCovarianceProbeError_shared_radius prior s a p k c K C₀ rate D
      z anchor ha ha₁ hp.1 hp.2 hc hrate hD hK hKD hExpInt hExp hPrecR hPrecGauss hAnchor
    apply he₀.2.trans
    apply ENNReal.ofReal_le_ofReal
    change 72*Real.sqrt a*p*R*F+Real.exp (-rate*k) ≤ B*p
    have h := mul_le_mul_of_nonneg_left
      (show 1 ≤ p by linarith only [hp.1]) (Real.exp_nonneg (-rate*k))
    unfold B
    nlinarith only [h]
  have h := empiricalRMS_tail_of_linear_lp (stdGaussian E) hq e hMeas hk hB hlp
  have hs : B*A ≤ F/8+T/3 := by
    unfold B
    calc
      _ = (72*Real.sqrt a*R*A)*F+Real.exp (-rate*k)*A := by ring
      _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_right hSlope hF).trans_eq (by ring)) hTail
  refine (measure_mono ?_).trans h
  intro g hg
  exact hs.trans_lt hg

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
