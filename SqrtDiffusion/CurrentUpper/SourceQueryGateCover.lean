import SqrtDiffusion.CurrentUpper.SourceQueryLaws

/-! Pointwise cover of regular accurate source prefixes by the measurable
numerical gate. No measurability of the regular-start set is required. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceQueryProblem
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The numerical gate holds before the current draw on every source
regular accurate prefix, including the first real queried node. -/
theorem gate_cover (i : Fin P.nodeCount) (p : E×(Fin P.nodeCount → E))
    (hreg : p.1∈P.regular)
    (hacc : sourceAccurateBefore P.mesh P.s sourceOracleAccuracy P.tolerance p.1 (P.cache p.1) (P.rawOracle p)
      (SqrtDiffusion.Channel.posteriorMean prior) (P.config.m+i.val)) :
    (tapeNode i p).1∈P.gate i := by
  have hindex : P.config.m+i.val≤(P.config.Jp+1)*P.config.m := by
    have hi := i.isLt
    change i.val<P.config.Jp*P.config.m at hi
    nlinarith only [hi]
  have hbound := source_prefix_numerical_gate S P.hd P.hds P.hepsilon P.hepsilon_one P.hdelta P.hdelta_one P.heta P.heta_one
    prior (s:=P.s) P.hDprior P.moment P.hh p.1 (P.cache p.1) (P.rawOracle p) P.lower P.upper hreg
    (P.config.m+i.val) hindex hacc
  have hpos : P.position i (tapeNode i p).1=
      SqrtDiffusion.Predictor.NovemberCausal.position P.mesh p.1 (P.cache p.1)
        (sourceOracle P.mesh (P.cache p.1) (P.rawOracle p)) (P.config.m+i.val) :=
    sourceFiniteTapePosition_eq_actual P.mesh P.s P.tilt id P.cache P.meanOracle i p
  change ()∈sourceNumericalGate prior (P.s+P.nodeTime i) P.tilt P.ell regularTubeExponent P.Cmoment P.config.D
    (P.Ccov*P.level) 1
    (fun _ : Unit => P.reference i (tapeNode i p).1) (fun _ => P.position i (tapeNode i p).1)
    (fun _ => P.anchor i (tapeNode i p).1)
  rw [hpos]
  exact hbound

end SqrtDiffusion.CurrentUpper.SourceQueryProblem
