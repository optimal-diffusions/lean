import SqrtDiffusion.CurrentUpper.SourceSiteUnion
import SqrtDiffusion.CurrentUpper.SourceSiteSizes
import SqrtDiffusion.CurrentUpper.SourceSiteRateScalar

/-! Literal good-grid-time probability with absolute coefficients fixed
before all dimensions, priors, score fields and accuracy parameters. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal

def sourceSiteNodeCoefficient (S : SourceProbabilityCalibration) : ℝ:=
  paperPredictorCubic S.source.source.tuning.CJ S.source.source.tuning.Cr S.source.source.tuning.Cm+1

def sourceSiteNumericalCoefficient (S : SourceProbabilityCalibration) : ℝ:=
  3+(6+2048*((1:ℝ)+1))+sourceNodesConstant*sourceSiteNodeCoefficient S*(48:ℝ)^3

def sourceSiteScoreCoefficient (S : SourceProbabilityCalibration) : ℝ:=
  nativeBankFactor 17 S.source.source.tuning.sigmaScale+
    sourceNodesConstant*sourceSiteNodeCoefficient S/(2*S.source.source.tuning.sigmaScale)

def sourceSiteCoefficient (S : SourceProbabilityCalibration) : ℝ:=
  max (sourceSiteNumericalCoefficient S) (sourceSiteScoreCoefficient S)

theorem sourceSiteNodeCoefficient_pos (S : SourceProbabilityCalibration) : 0<sourceSiteNodeCoefficient S := by
  have hJ:=S.source.source.tuning.hCJ
  have hr:=S.source.source.tuning.hCr
  have hm:=S.source.source.tuning.hCm
  unfold sourceSiteNodeCoefficient paperPredictorCubic
  positivity

namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

theorem good_failure_rate :
    let ell:=P.parameters.ell d
    let J:=P.parameters.scaleCount d
    let H:=availableWeight J (P.config.hf (P.parameters.gridCount d)) P.site
    P.law.real {v : P.Data | ¬P.Good v}≤
      sourceSiteNumericalCoefficient S*((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+
        sourceSiteScoreCoefficient S*ell^4*H*P.esc^2/P.eta := by
  intro ell J H
  let A:=sourceSiteNodeCoefficient S
  let NP:=(((P.config.Jp+1)*P.config.m:ℕ):ℝ)
  let C:=sourceNodesConstant*NP
  let r1:=Real.exp (-ell)
  let r2:=((J+1:ℕ):ℝ)*(2*Real.exp (-ell/4))
  let r3:=(6+2048*(P.parameters.Csel+1))*Real.exp (-ell/1024)+
    nativeBankFactor 17 P.parameters.cSigma*H*P.esc^2*ell^4/P.eta
  let r4:=C*(((J+1:ℕ):ℝ)*Real.exp (-ell/8)+P.esc^2*H/(2*P.eta*P.config.sigma))
  have hH : 0≤H:=availableWeight_nonneg J P.gridSetup.fine_pos.le P.site
  have heta:=P.heta
  have hsigmap:=P.gridSetup.step
  have hB : 0≤nativeBankFactor 17 P.parameters.cSigma:=by unfold nativeBankFactor; positivity
  have hCs : 0≤P.parameters.Csel+1:=by change 0≤(1:ℝ)+1; norm_num
  have hC : 0≤C:=mul_nonneg sourceNodesConstant_pos.le (Nat.cast_nonneg _)
  have hp1 : 0≤r1:=(Real.exp_pos _).le
  have hp2 : 0≤r2:=by dsimp [r2]; positivity
  have hp3 : 0≤r3:=by dsimp [r3]; positivity
  have hp4 : 0≤r4:=by dsimp [r4]; positivity
  have hraw:=P.good_failure_budget
  have hadd : ENNReal.ofReal r1+ENNReal.ofReal r2+ENNReal.ofReal r3+ENNReal.ofReal r4=
      ENNReal.ofReal (r1+r2+r3+r4):=by
    rw [←ENNReal.ofReal_add hp1 hp2,←ENNReal.ofReal_add (add_nonneg hp1 hp2) hp3,
      ←ENNReal.ofReal_add (add_nonneg (add_nonneg hp1 hp2) hp3) hp4]
  have hraw' : P.law {v : P.Data | ¬P.Good v}≤ENNReal.ofReal (r1+r2+r3+r4):=hraw.trans_eq hadd
  have hreal:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw'
  rw [ENNReal.toReal_ofReal (add_nonneg (add_nonneg (add_nonneg hp1 hp2) hp3) hp4)] at hreal
  have hNP : NP≤A*ell^3:=P.predictor_count_cubic
  have hsigma : P.config.sigma*ell=S.source.source.tuning.sigmaScale:=
    div_mul_cancel₀ _ (zero_lt_one.trans_le P.gridSetup.confidence).ne'
  have hscalar:=source_site_rate_scalar (esc:=P.esc) P.gridSetup.confidence hNP (sourceSiteNodeCoefficient_pos S).le
    (show (1:ℝ)≤((J+1:ℕ):ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le J))
    P.heta P.gridSetup.step hsigma hH sourceNodesConstant_pos.le
    (show 0≤6+2048*(P.parameters.Csel+1) by positivity)
    (bankB:=nativeBankFactor 17 P.parameters.cSigma)
  have Hrate : r1+r2+r3+r4≤sourceSiteNumericalCoefficient S*((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+
      sourceSiteScoreCoefficient S*ell^4*H*P.esc^2/P.eta:=by
    exact hscalar
  exact hreal.trans Hrate

theorem good_failure_rate_single :
    let ell:=P.parameters.ell d
    let J:=P.parameters.scaleCount d
    let H:=availableWeight J (P.config.hf (P.parameters.gridCount d)) P.site
    P.law.real {v : P.Data | ¬P.Good v}≤sourceSiteCoefficient S*
      (((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+ell^4*H*P.esc^2/P.eta) := by
  intro ell J H
  have hH : 0≤H:=availableWeight_nonneg J P.gridSetup.fine_pos.le P.site
  have heta:=P.heta
  have hn:=mul_le_mul_of_nonneg_right (le_max_left (sourceSiteNumericalCoefficient S) (sourceSiteScoreCoefficient S))
    (show 0≤((J+1:ℕ):ℝ)*Real.exp (-ell/1024) by positivity)
  have hs:=mul_le_mul_of_nonneg_right (le_max_right (sourceSiteNumericalCoefficient S) (sourceSiteScoreCoefficient S))
    (show 0≤ell^4*H*P.esc^2/P.eta by positivity)
  have Hrate:=add_le_add hn hs
  have he : sourceSiteNumericalCoefficient S*((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+
      sourceSiteScoreCoefficient S*ell^4*H*P.esc^2/P.eta≤sourceSiteCoefficient S*
      (((J+1:ℕ):ℝ)*Real.exp (-ell/1024)+ell^4*H*P.esc^2/P.eta):=by
    dsimp only [sourceSiteCoefficient]
    convert Hrate using 1 <;> ring
  exact P.good_failure_rate.trans he

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
