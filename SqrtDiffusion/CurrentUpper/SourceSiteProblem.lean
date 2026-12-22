import SqrtDiffusion.CurrentUpper.SourceGridGeometry
import SqrtDiffusion.CurrentUpper.SourceAccuracyMeasurable
import SqrtDiffusion.CurrentUpper.RegularityCurrent
import SqrtDiffusion.CurrentUpper.SourceGridDraw

/-! Original global hypotheses at one deterministic site. Each feasible
length supplies the literal local query problem with all grid gates derived. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal

structure SourceSiteProblem (S : SourceProbabilityCalibration) (d : ℕ)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] where
  ds : ℝ
  epsilon : ℝ
  delta : ℝ
  eta : ℝ
  esc : ℝ
  Dprior : ℝ
  hd : 1≤d
  hds : 1≤ds
  hdsd : ds≤d
  hepsilon : 0<epsilon
  hepsilon_one : epsilon≤1
  hdelta : 0<delta
  hdelta_one : delta≤1
  heta : 0<eta
  heta_one : eta≤1
  hDprior : 0≤Dprior
  moment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior
  intrinsic : Channel.intrinsicDimension d delta prior.support≤ds
  score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  score_measurable : Measurable (Function.uncurry score)
  risk : SqrtDiffusion.Digestion.HeatScoreRisk prior delta score esc
  site : Site ((sourceProblemParameters S ds epsilon delta eta).gridCount d)
  live : site.val<(sourceProblemParameters S ds epsilon delta eta).gridCount d

namespace SourceSiteProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)

def parameters : Parameters:=sourceProblemParameters S P.ds P.epsilon P.delta P.eta
def config : ProgramConfig:=P.parameters.config d
def time : ℝ:=uniformClock P.config.a P.config.b P.site

theorem gridSetup : P.parameters.GridSetup d:=by
  have hC : 2≤P.parameters.Cstar:=by
    change 2≤S.source.Cstar
    linarith only [S.source.confidence.large]
  exact P.parameters.gridSetup P.hd P.hds P.heta P.heta_one P.hdelta P.hdelta_one
    P.hepsilon P.hepsilon_one S.source.source.tuning.sigmaScale_pos S.source.source.tuning.sigmaScale_le_half hC

/-- No interval-admissibility or cutoff premise is requested from a local
caller: both are consequences of membership in the actual allowed grid. -/
def atLength (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    SourceQueryProblem S d prior where
  ds:=P.ds
  epsilon:=P.epsilon
  delta:=P.delta
  eta:=P.eta
  esc:=P.esc
  Dprior:=P.Dprior
  s:=P.time
  h:=P.config.stepAt (P.parameters.gridCount d) j
  hd:=P.hd
  hds:=P.hds
  hepsilon:=P.hepsilon
  hepsilon_one:=P.hepsilon_one
  hdelta:=P.hdelta
  hdelta_one:=P.hdelta_one
  heta:=P.heta
  heta_one:=P.heta_one
  hDprior:=P.hDprior
  moment:=P.moment
  hh:=(source_grid_length_bounds P.parameters P.gridSetup j).1
  endTime:=source_grid_length_end P.config P.gridSetup.time P.gridSetup.count P.site j hj.2
  lower:=(source_grid_length_bounds P.parameters P.gridSetup j).2.1
  upper:=(source_grid_length_bounds P.parameters P.gridSetup j).2.2
  score:=P.score
  score_measurable:=P.score_measurable
  risk:=P.risk

theorem local_parameters (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    (P.atLength j hj).parameters=P.parameters := rfl

theorem local_time (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    (P.atLength j hj).s=P.time := rfl

theorem local_tape_length (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    (P.atLength j hj).nodeCount=P.config.Jp*P.config.m := rfl

end SourceSiteProblem
end SqrtDiffusion.CurrentUpper
