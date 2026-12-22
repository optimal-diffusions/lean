import SqrtDiffusion.CurrentUpper.SourcePrefixGeometry
import SqrtDiffusion.CurrentUpper.SourceReferenceLaw
import SqrtDiffusion.CurrentUpper.SourceTapeAccuracy
import SqrtDiffusion.CurrentUpper.SourceNodeGateBound
import SqrtDiffusion.Algorithm.DigestionCutoffCalibration

/-! Transparent packaging of the original local source assumptions and
literal startup-free Gaussian program for the query-accuracy lemma. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

def sourceProblemParameters (S : SourceProbabilityCalibration) (ds ε δ η : ℝ) : Parameters :=
  S.source.source.tuning.nativeTable.install S.source.Cstar ds ε δ η

structure SourceQueryProblem (S : SourceProbabilityCalibration) (d : ℕ)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] where
  ds : ℝ
  epsilon : ℝ
  delta : ℝ
  eta : ℝ
  esc : ℝ
  Dprior : ℝ
  s : ℝ
  h : ℝ
  hd : 1≤d
  hds : 1≤ds
  hepsilon : 0<epsilon
  hepsilon_one : epsilon≤1
  hdelta : 0<delta
  hdelta_one : delta≤1
  heta : 0<eta
  heta_one : eta≤1
  hDprior : 0≤Dprior
  moment : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior
  hh : 0<h
  endTime : s+h≤-Real.log delta/2
  lower : let c := (sourceProblemParameters S ds epsilon delta eta).config d
    c.sigma/(2*c.D)≤h
  upper : let c := (sourceProblemParameters S ds epsilon delta eta).config d
    h≤c.sigma/max (Real.sqrt c.D) (eta*c.D)
  score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  score_measurable : Measurable (Function.uncurry score)
  risk : SqrtDiffusion.Digestion.HeatScoreRisk prior delta score esc

namespace SourceQueryProblem
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)
local notation "E" => EuclideanSpace ℝ (Fin d)

def parameters : Parameters := sourceProblemParameters S P.ds P.epsilon P.delta P.eta
def config : ProgramConfig := P.parameters.config d
def ell : ℝ := P.parameters.ell d
def level : ℝ := 4*P.config.sigma/P.h
def tolerance : ℝ := Real.sqrt (P.eta*P.level)
def tilt : ℝ := S.source.source.tuning.ca*P.eta*P.h
def Creg (_P : SourceQueryProblem S d prior) : ℝ := sourceRegularityCoefficient S.source.source.tuning.analytic.amp
def Cmoment (_P : SourceQueryProblem S d prior) : ℝ := sourceProbabilityMomentConstant S.source.source.tuning.analytic.amp
def Ccov : ℝ := regularTubeConstant P.Creg

def mesh : NodalMesh P.config.r := squareMesh P.h P.config.m P.config.Jp P.config.r
  ((S.source.source.tuning.mesh P.heta P.heta_one).2.2.1)
  ((S.source.source.tuning.mesh P.heta P.heta_one).2.2.2.1)

def nodeCount : ℕ := P.config.Jp*P.config.m
def meanOracle : ℝ → E → E := SqrtDiffusion.Oracle.normalizedField P.score
def cache : E → E := P.meanOracle P.s

def rawOracle (p : E×(Fin P.nodeCount → E)) : ℕ → E → E :=
  sourceGaussianValue P.mesh P.s P.tilt (P.cache p.1) (sourceFiniteNoise p.2) P.meanOracle

def regular : Set E :=
  {z | RegularPoint prior (s:=P.s) P.hDprior P.moment P.hh P.ell P.config.D P.level P.Creg z}

def accurate (p : E×(Fin P.nodeCount → E)) : Prop :=
  sourceAccurateBefore P.mesh P.s sourceOracleAccuracy P.tolerance p.1 (P.cache p.1) (P.rawOracle p)
    (SqrtDiffusion.Channel.posteriorMean prior) ((P.config.Jp+1)*P.config.m)

def failure : Set (E×(Fin P.nodeCount → E)) := Prod.fst ⁻¹' P.regular∩{p | ¬P.accurate p}
def law : Measure (E×(Fin P.nodeCount → E)) :=
  (SqrtDiffusion.Channel.outputLaw prior P.s).prod (Measure.pi fun _ : Fin P.nodeCount => stdGaussian E)

def nodeTime (i : Fin P.nodeCount) : ℝ := P.mesh.time (P.config.m+i.val)
def queriedTime (i : Fin P.nodeCount) : ℝ := nodeQueryTime P.s (P.nodeTime i) P.tilt

def reference (i : Fin P.nodeCount) (p : E×(Fin i.val → E)) : E :=
  exactElapsed prior P.hDprior P.moment (le_add_of_nonneg_right (a:=P.s) P.hh.le) p.1 (P.nodeTime i)

def position (i : Fin P.nodeCount) : E×(Fin i.val → E) → E :=
  sourceFiniteTapePosition P.mesh P.s P.tilt id P.cache P.meanOracle i.val

def anchor (i : Fin P.nodeCount) (p : E×(Fin i.val → E)) : E := Real.exp (P.nodeTime i) • P.cache p.1

def gate (i : Fin P.nodeCount) : Set (E×(Fin i.val → E)) :=
  sourceNumericalGate prior (P.s+P.nodeTime i) P.tilt P.ell regularTubeExponent P.Cmoment P.config.D
    (P.Ccov*P.level) 1 (P.reference i) (P.position i) (P.anchor i)

def prefixLaw (i : Fin P.nodeCount) : Measure (E×(Fin i.val → E)) :=
  (SqrtDiffusion.Channel.outputLaw prior P.s).prod (Measure.pi fun _ : Fin i.val => stdGaussian E)

theorem nodeTime_mem (i : Fin P.nodeCount) : P.nodeTime i∈Icc (0:ℝ) P.h := by
  have hm := (S.source.source.tuning.mesh P.heta P.heta_one).2.2.1
  have hclock : StrictMono P.mesh.time := strictMono_nat_of_lt_succ (elapsedTime_lt_succ P.hh hm P.config.Jp)
  have hzero : P.mesh.time 0=0 := elapsedTime_zero P.h P.config.m P.config.Jp
  have hbound : P.config.m+i.val≤(P.config.Jp+1)*P.config.m := by
    have hi := i.isLt
    change i.val<P.config.Jp*P.config.m at hi
    nlinarith only [hi]
  exact ⟨hzero ▸ hclock.monotone (Nat.zero_le _),(hclock.monotone hbound).trans_eq
    (elapsedTime_terminal P.h P.config.Jp hm)⟩

theorem queriedTime_le_end (i : Fin P.nodeCount) : P.queriedTime i≤P.s+P.h := by
  have hm := S.source.source.tuning.mesh P.heta P.heta_one
  exact source_query_time_cutoff P.hh P.heta.le S.source.source.tuning.hca.le hm.2.2.1 hm.2.1
    hm.2.2.2.2.2.2.2 P.s i

end SourceQueryProblem
end SqrtDiffusion.CurrentUpper
