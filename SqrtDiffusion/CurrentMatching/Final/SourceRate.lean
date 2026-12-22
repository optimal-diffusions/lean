import SqrtDiffusion.CurrentMatching.Final.CappedComparison
import SqrtDiffusion.CurrentMatching.Constants.OperationalMargins

/-! Final Hellinger arithmetic at the literal source table, keeping the
sharp geometric score term until the last square root. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Final
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.CurrentMatching.Constants SqrtDiffusion.CurrentUpper

theorem sqrt_score_energy {T esc eta : ℝ} (hT : 0≤T) (hsc : 0≤esc) (_heta : 0<eta) :
    Real.sqrt (T*esc^2/eta)=Real.sqrt T*esc/Real.sqrt eta := by
  rw [Real.sqrt_div (by positivity : 0≤T*esc^2),Real.sqrt_mul hT,Real.sqrt_sq hsc]

variable {d : ℕ} {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X]

theorem source_capped_rate (S : PrintedCalibration 4)
    (P : SourceSiteProblem S.final.common.source.source d prior) (hsc : 0≤P.esc)
    (exact auxiliary query : Measure H) [IsProbabilityMeasure exact]
    [IsProbabilityMeasure auxiliary] [IsProbabilityMeasure query]
    (native target : Measure X) [IsProbabilityMeasure native] [IsProbabilityMeasure target]
    (read : H → X) (hread : Measurable read) (bad : Set H)
    (hKL : klDiv exact auxiliary≤ENNReal.ofReal ((P.config.b-P.config.a)*P.esc^2/P.eta))
    (hTV : totalVariationDistance auxiliary query≤
      (P.parameters.gridCount d:ℝ)*(2:ℝ)^(1-P.parameters.ell d)+auxiliary.real bad)
    (hBad : exact.real bad≤
      sourceGridCoefficient S.final.common.source.source*(P.parameters.ell d)^3*P.config.D*
        Real.exp (-(P.parameters.ell d)/1024)+
      sourceSiteCoefficient S.final.common.source.source*(P.parameters.ell d)^4*P.esc^2/P.eta*
        (((P.parameters.scaleCount d:ℝ)+1)*(P.config.b-P.config.a)))
    (hCap : totalVariationDistance (exact.map read) target≤
      sourceGridCoefficient S.final.common.source.source*(P.parameters.ell d)^3*P.config.D*
        Real.exp (-(P.parameters.ell d)/1024)+
      sourceSiteCoefficient S.final.common.source.source*(P.parameters.ell d)^4*P.esc^2/P.eta*
        (((P.parameters.scaleCount d:ℝ)+1)*(P.config.b-P.config.a))+
      sourceCountFailureCoefficient S.final.common.source.source.source*(P.parameters.ell d)^3*
        P.config.D*Real.exp (-(4*P.parameters.ell d))+P.epsilon^4/16)
    (hInit : Real.sqrt (squaredHellinger native (query.map read))≤P.epsilon/Real.sqrt 8) :
    Real.sqrt (squaredHellinger native target)≤
      P.epsilon+(P.parameters.ell d)^3*P.esc/Real.sqrt P.eta := by
  let ell := P.parameters.ell d
  let T := P.config.b-P.config.a
  let grid := sourceGridCoefficient S.final.common.source.source*ell^3*P.config.D*Real.exp (-ell/1024)
  let score := sourceSiteCoefficient S.final.common.source.source*ell^4*P.esc^2/P.eta*
    (((P.parameters.scaleCount d:ℝ)+1)*T)
  let count := sourceCountFailureCoefficient S.final.common.source.source.source*ell^3*P.config.D*Real.exp (-(4*ell))
  have hT : 0≤T := sub_nonneg.mpr P.gridSetup.time.le
  have he : 0≤ell := zero_le_one.trans P.gridSetup.confidence
  have hD : 0≤P.config.D := zero_le_one.trans P.gridSetup.dimension
  have hσ := S.final.common.tuning.source.tuning.sigmaScale_pos
  have hA := (sourceSiteCoefficient_pos S.final.common.source.source).le
  have hGrid : 0≤grid := by dsimp [grid,sourceGridCoefficient]; positivity
  have hScore : 0≤score := by dsimp [score]; have heta:=P.heta; positivity
  have hCount : 0≤count := by dsimp [count,sourceCountFailureCoefficient]; positivity
  have hEnergy : 0≤T*P.esc^2/P.eta := by have heta:=P.heta; positivity
  have hLocal : 0≤(P.parameters.gridCount d:ℝ)*(2:ℝ)^(1-ell) := by positivity
  have HR := capped_comparison exact auxiliary query native target read hread bad
    hEnergy hLocal hGrid hCount hScore hKL hTV hBad hCap hInit
  rw [sqrt_score_energy hT hsc P.heta] at HR
  apply S.final.source_simultaneous_error_closeout P hsc
  dsimp only [grid,score,count,ell,T] at HR
  simpa only [div_eq_mul_inv,mul_assoc] using HR

end SqrtDiffusion.CurrentMatching.Final
