import SqrtDiffusion.CurrentUpper.DriftMoment
import SqrtDiffusion.CurrentUpper.SourceNodeShift

/-! The actual Gaussian posterior-shift lemma supplies the sharp residual
moment, without a Gaussian cutoff or an assumed error distribution. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory SqrtDiffusion.Posterior
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open scoped ENNReal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem referencePosteriorError_shift_memLp (prior : Measure E) [IsProbabilityMeasure prior]
    (s eta tau : ℝ) (x cache : E) {c C D p L eps : ℝ}
    (hc : 0<c) (hC : 0≤C) (hD : 1≤D) (heta : 0<eta) (htau : 0<tau)
    (hp : 2≤p) (hL : 1≤L) (heps : 0≤eps)
    (hexp : Integrable (fun y => Real.exp (c*‖Channel.posteriorFluctuation prior
      (s+lag eta tau) x y‖^2)) (Channel.posterior prior (s+lag eta tau) x))
    (hbudget : (∫ y,Real.exp (c*‖Channel.posteriorFluctuation prior (s+lag eta tau) x y‖^2)
      ∂Channel.posterior prior (s+lag eta tau) x)≤Real.exp (C*D))
    (hsmall : referenceTilt eta tau≤posteriorShiftPrecisionConstant c C/(p*D))
    (hanchor : ‖Real.exp (lag eta tau) • cache-Channel.posteriorMean prior (s+lag eta tau) x‖≤C*Real.sqrt D)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+lag eta tau) x))≤L)
    (hscale : (posteriorShiftErrorConstant c C+1)*Real.sqrt (referenceTilt eta tau*p)*L≤eps) :
    MemLp (referencePosteriorError prior s eta tau x cache) (ENNReal.ofReal p) (stdGaussian E) ∧
      lpNorm (referencePosteriorError prior s eta tau x cache) (ENNReal.ofReal p) (stdGaussian E)≤eps := by
  have ha : 0<referenceTilt eta tau := by
    unfold referenceTilt
    exact sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (show 0<2*eta*tau by positivity))
  have H:=source_node_shift_memLp prior (s+lag eta tau) x (Real.exp (lag eta tau) • cache)
    hc hC hD ha hp hL hexp hbudget hsmall hanchor hcov
  change MemLp (referencePosteriorError prior s eta tau x cache) _ _ ∧
    eLpNorm (referencePosteriorError prior s eta tau x cache) _ _≤_ at H
  refine ⟨H.1,?_⟩
  rw [← toReal_eLpNorm,← ENNReal.toReal_ofReal heps]
  exact (ENNReal.toReal_le_toReal H.1.eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr
    (H.2.trans (ENNReal.ofReal_le_ofReal hscale))

end SqrtDiffusion.CurrentUpper
