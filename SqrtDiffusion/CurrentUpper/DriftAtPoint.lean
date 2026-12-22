import SqrtDiffusion.CurrentUpper.DriftShift
import SqrtDiffusion.CurrentUpper.DriftTilt

/-! Sharp moment at every positive-time reference marginal once the source
near-flow theorem has supplied the actual posterior moment and covariance. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory SqrtDiffusion.Posterior
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem calibrated_referenceResidual {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {ca amp σ cSigma D eta h ell s tau : ℝ}
    (hca : 0<ca) (hamp : 0<amp) (hσ : 0<σ) (hD : 1≤D) (heta : 0<eta) (heta1 : eta≤1)
    (hh : 0<h) (hh8 : h≤1/8) (hell : 2≤ell) (hσell : σ*ell=cSigma)
    (hreserve : cSigma≤sourceDriftReserve ca amp)
    (hhi : h≤σ/max (Real.sqrt D) (eta*D))
    (hlev : 1≤4*σ/h) (hlevD : 4*σ/h≤8*D) (ht0 : 0<tau) (hth : tau≤h)
    (x cache vel : EuclideanSpace ℝ (Fin d))
    (hexp : Integrable (fun y => Real.exp (regularTubeExponent*‖Channel.posteriorFluctuation prior
      (s+lag eta tau) x y‖^2)) (Channel.posterior prior (s+lag eta tau) x))
    (hbudget : (∫ y,Real.exp (regularTubeExponent*‖Channel.posteriorFluctuation prior (s+lag eta tau) x y‖^2)
      ∂Channel.posterior prior (s+lag eta tau) x)≤Real.exp
        (regularTubeConstant (sourceRegularityCoefficient amp)*D))
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+lag eta tau) x))≤
      regularTubeConstant (sourceRegularityCoefficient amp)*(4*σ/h))
    (hcenter : ‖Channel.posteriorMean prior (s+lag eta tau) x-Real.exp (lag eta tau) • cache‖≤3*Real.sqrt (4*σ/h))
    (hdefect : (1-eta)*‖Channel.posteriorMean prior (s+lag eta tau) x-vel‖≤Real.sqrt (eta*(4*σ/h))) :
    MemLp (referenceResidual prior s eta tau x cache vel) (ENNReal.ofReal ell)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
      lpNorm (referenceResidual prior s eta tau x cache vel) (ENNReal.ofReal ell)
        (stdGaussian (EuclideanSpace ℝ (Fin d)))≤16*Real.sqrt (eta*(4*σ/h)) := by
  let lev:=4*σ/h
  let eps:=Real.sqrt (eta*lev)
  let Ccov:=regularTubeConstant (sourceRegularityCoefficient amp)
  let C:=sourceProbabilityMomentConstant amp
  have hlev0 : 0≤lev:=zero_le_one.trans hlev
  have hD0 : 0≤D:=zero_le_one.trans hD
  have hC9 : 9≤C:=le_max_left _ _
  have hCC : Ccov≤C:=le_max_right _ _
  have hCreg : 1≤sourceRegularityCoefficient amp:=(sourceRegularityCoefficient_bounds hamp).1
  have hCcov : 1≤Ccov:=(by nlinarith only [hCreg] : 1≤16*sourceRegularityCoefficient amp).trans (le_max_right _ _)
  have hc : 0<regularTubeExponent:=regularTube_constants_pos.2.1
  have ha:=referenceTilt_le_four heta.le heta1 ht0.le hth hh8
  have hnum:=source_drift_scalar_margins hca hamp hσ hD heta hh
    (by linarith only [hell] : 1≤ell) hσell hreserve hhi ha.1 ha.2
  dsimp only at hnum
  have hanchor : ‖Real.exp (lag eta tau) • cache-Channel.posteriorMean prior (s+lag eta tau) x‖≤C*Real.sqrt D := by
    rw [norm_sub_rev]
    have hsqrt : Real.sqrt lev≤3*Real.sqrt D := by
      nlinarith only [Real.sq_sqrt hlev0,Real.sq_sqrt hD0,hlevD,Real.sqrt_nonneg lev,Real.sqrt_nonneg D]
    have H:=mul_le_mul_of_nonneg_right hC9 (Real.sqrt_nonneg D)
    exact hcenter.trans (by nlinarith only [hsqrt,H])
  have hmom : (∫ y,Real.exp (regularTubeExponent*‖Channel.posteriorFluctuation prior (s+lag eta tau) x y‖^2)
      ∂Channel.posterior prior (s+lag eta tau) x)≤Real.exp (C*D) :=
    hbudget.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC hD0))
  have hscale : (posteriorShiftErrorConstant regularTubeExponent C+1)*
      Real.sqrt (referenceTilt eta tau*ell)*(Ccov*lev)≤eps := by
    convert hnum.2 using 1
    dsimp only [sourceProbabilityShiftCoefficient,Ccov,C]
    ring
  have hshift:=referencePosteriorError_shift_memLp prior s eta tau x cache hc
    (by linarith only [hC9] : 0≤C) hD heta ht0 hell
    (one_le_mul_of_one_le_of_one_le hCcov hlev) (Real.sqrt_nonneg _)
    hexp hmom hnum.1 hanchor hcov hscale
  exact referenceResidual_sharp_memLp prior heta.le heta1 ht0.le (hth.trans hh8) hell hlev0
    rfl x cache vel hcenter hdefect hshift.1 hshift.2

end SqrtDiffusion.CurrentUpper
