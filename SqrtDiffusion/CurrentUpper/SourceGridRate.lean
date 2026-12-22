import SqrtDiffusion.CurrentUpper.SourceGridBadUnion
import SqrtDiffusion.CurrentUpper.SourceSiteSizes

/-! The literal simultaneous-grid exceptional scale. All four events
are the actual tests on the common physical product; no visit conditioning. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.NovemberGridPadding.SinglePath

def sourceGridCoefficient (S : SourceProbabilityCalibration) : ℝ:=
  3*sourceSiteCoefficient S*(2+1/S.source.source.tuning.sigmaScale)

namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

theorem all_sites_bad_rate :
    let ell:=P.parameters.ell d
    P.physicalLaw.real (⋃ s,P.siteFailure s)≤sourceGridCoefficient S*
      (ell^3*P.config.D*Real.exp (-ell/1024)+ell^6*P.esc^2/P.eta) := by
  intro ell
  let N:=P.parameters.gridCount d
  let J:=P.parameters.scaleCount d
  let T:=P.config.b-P.config.a
  let F:=2+1/S.source.source.tuning.sigmaScale
  have he : 1≤ell:=P.gridSetup.confidence
  have he0 : 0≤ell:=zero_le_one.trans he
  have hD : 1≤P.config.D:=P.gridSetup.dimension
  have hsigma:=S.source.source.tuning.sigmaScale_pos
  have hF : 1≤F:=by
    have hp : 0≤1/S.source.source.tuning.sigmaScale:=by positivity
    dsimp only [F]
    linarith only [hp]
  have hF0 : 0≤F:=zero_le_one.trans hF
  have hC:=(sourceSiteCoefficient_pos S).le
  have heta:=P.heta
  have hT : 0≤T:=(sub_pos.mpr P.gridSetup.time).le
  have hPow : 1≤P.config.D*ell^2:=hD.trans
    (le_mul_of_one_le_right (zero_le_one.trans hD) (one_le_pow₀ he))
  have hNbase : (N:ℝ)≤(1+1/S.source.source.tuning.sigmaScale)*P.config.D*ell^2:=P.ledgerSizes.fineCount
  have hN : ((N+1:ℕ):ℝ)≤F*P.config.D*ell^2:=by
    push_cast
    dsimp only [F]
    nlinarith only [hNbase,hPow]
  have hJ : ((J+1:ℕ):ℝ)≤3*ell:=by simpa only [Nat.cast_add,Nat.cast_one] using P.ledgerSizes.depth
  have hNJ : ((N+1:ℕ):ℝ)*((J+1:ℕ):ℝ)≤3*F*P.config.D*ell^3:=by
    have H:=mul_le_mul hN hJ (Nat.cast_nonneg (J+1)) (by positivity : 0≤F*P.config.D*ell^2)
    convert H using 1
    ring
  have hJT : ((J+1:ℕ):ℝ)*T≤3*ell^2:=by
    have hHorizon : T≤ell:=P.gridSetup.horizon
    have H:=mul_le_mul hJ hHorizon hT (by positivity : 0≤3*ell)
    convert H using 1
    ring
  have hn:=mul_le_mul_of_nonneg_right hNJ (Real.exp_pos (-ell/1024)).le
  have hs:=mul_le_mul_of_nonneg_left hJT (show 0≤ell^4*P.esc^2/P.eta by positivity)
  have hraw:=P.all_sites_bad_union
  have H:=mul_le_mul_of_nonneg_left (add_le_add hn hs) hC
  have hmain : sourceSiteCoefficient S*
      (((N+1:ℕ):ℝ)*((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+ell^4*P.esc^2/P.eta*(((J+1:ℕ):ℝ)*T))≤
      3*sourceSiteCoefficient S*F*(ell^3*P.config.D*Real.exp (-ell/1024))+
        3*sourceSiteCoefficient S*(ell^6*P.esc^2/P.eta):=by
    convert H using 1
    ring
  have hc : 3*sourceSiteCoefficient S≤3*sourceSiteCoefficient S*F:=
    le_mul_of_one_le_right (by positivity) hF
  have hh:=add_le_add_left (mul_le_mul_of_nonneg_right hc
    (show 0≤ell^6*P.esc^2/P.eta by positivity))
      (3*sourceSiteCoefficient S*F*(ell^3*P.config.D*Real.exp (-ell/1024)))
  have hf : 3*sourceSiteCoefficient S*F*(ell^3*P.config.D*Real.exp (-ell/1024))+
      3*sourceSiteCoefficient S*(ell^6*P.esc^2/P.eta)≤sourceGridCoefficient S*
        (ell^3*P.config.D*Real.exp (-ell/1024)+ell^6*P.esc^2/P.eta):=by
    dsimp only [sourceGridCoefficient,F] at *
    convert hh using 1 <;> ring
  exact hraw.trans (hmain.trans hf)

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
