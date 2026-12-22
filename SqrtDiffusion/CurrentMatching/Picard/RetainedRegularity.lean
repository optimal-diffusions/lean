import SqrtDiffusion.CurrentMatching.Picard.Limit
import SqrtDiffusion.CurrentMatching.Picard.RegularityCoefficient
import SqrtDiffusion.CurrentUpper.Regularity

/-! The named flow is regular on the literal larger-exponent retained set.
The existing physical regularity receiver is used with amp*Csp/4 so its
four-D notation gives exactly the source pD, not an inflated time radius. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior Real
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.CurrentUpper
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

set_option maxHeartbeats 1200000 in
theorem retained_regular (P : Parameters) (s : ℝ)
    (hL : P.p*P.h*P.L≤transportReserve) (hD : P.p*P.h*sqrt P.D≤transportReserve)
    {ell amp : ℝ} (hell : 1≤ell) (hamp : 0<amp) (hlog : log (2+P.D)≤2*ell)
    (hPp : P.p=amp*(paperFixedSpacing*ell)) (hOrigin : P.τ=min P.h (1/(P.p*P.D)))
    (hTaper : P.γ=1/48) {Dprior : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    {z : EuclideanSpace ℝ ι} (hz : z∈retainedSet prior P s (Nat.ceil (16*ell)+1)) :
    RegularPoint prior (s:=s) hDprior hm P.step_pos ell P.D P.L (sourceRegularityCoefficient amp) z := by
  obtain ⟨H⟩:=retained_limit prior P s hL hD hell hlog hz
  have hInit:=(retainedSet_previous prior P s _ hz).1
  have hp2:=H.exactFlowP2 prior P s hInit hDprior hm
  have hTau : min P.h (1/((amp*paperFixedSpacing/4)*ell*(4*P.D)))=P.τ := by
    rw [hOrigin,hPp]
    congr 2
    ring
  have hA : P.A/4=(P.cA/4)*sqrt P.L := by unfold Parameters.A; ring
  have hp2' : ExactFlowP2 prior (s:=s) hDprior hm P.step_pos z P.γ
      (min P.h (1/((amp*paperFixedSpacing/4)*ell*(4*P.D))))
      ((P.cA/4)*sqrt P.L) (complexVelocityConstant*P.L) := by
    simpa only [hTau,hA] using hp2
  have hC1 : 1/P.γ≤sourceRegularityCoefficient amp := by
    have H:=(sourceRegularityCoefficient_bounds hamp).2.2
    have H':=((le_max_left ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient)).trans H)
    rw [hTaper]
    norm_num [paperFixedSpacing] at H' ⊢
    nlinarith
  have hCamp : 4*(amp*paperFixedSpacing/4)/P.γ≤sourceRegularityCoefficient amp := by
    have H:=(sourceRegularityCoefficient_bounds hamp).2.2
    have H':=((le_max_left ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient)).trans H)
    rw [hTaper]
    nlinarith
  have hCov : complexVelocityConstant*P.L≤sourceRegularityCoefficient amp*P.L := by
    apply mul_le_mul_of_nonneg_right _ (by linarith [P.level])
    have H:=(sourceRegularityCoefficient_bounds hamp).2.2
    have H':=(le_max_right ((2+amp*paperFixedSpacing)/(1/48:ℝ)) (2*sourceCovarianceCoefficient)).trans H
    rw [sourceCovarianceCoefficient_value] at H'
    norm_num [complexVelocityConstant] at *
    linarith
  exact regular_of_exactFlowP2 prior hDprior hm P.step_pos (by linarith) (by linarith [P.dimension])
    (by linarith [P.level]) P.taper_pos (by norm_num [paperFixedSpacing]; positivity)
    (by linarith [P.amplitude_pos]) (by linarith [P.amplitude_small]) hC1 hCamp hCov z hInit.2
    (H.smooth prior P s z hDprior hm) hp2'

end SqrtDiffusion.CurrentMatching.Picard
