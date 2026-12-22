import SqrtDiffusion.CurrentUpper.SourceQueryLaws
import SqrtDiffusion.CurrentUpper.SourceProgramConfig

/-! The source query problem and installed native row use identical tilt,
clipping radius, depth and square-mesh clock. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceQueryProblem
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Predictor.NovemberCausal
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)

theorem tilt_eq_native : P.tilt=P.config.eta*P.h/P.config.Ca := by
  change S.source.source.tuning.ca*P.eta*P.h=P.eta*P.h/(S.source.source.tuning.ca)⁻¹
  rw [div_inv_eq_mul]
  ring

theorem radius_eq_native : (sourceProgramConfig P.config).localRadius P.h=256*P.tolerance := by
  rw [sourceProgramConfig_localRadius]
  rfl

theorem depth_eq_native : P.config.order=Nat.ceil (2*P.ell):=rfl

theorem mesh_time_zero : P.mesh.time 0=0:=elapsedTime_zero P.h P.config.m P.config.Jp

theorem mesh_time_strict (i : ℕ) : P.mesh.time i<P.mesh.time (i+1):=
  elapsedTime_lt_succ P.hh ((S.source.source.tuning.mesh P.heta P.heta_one).2.2.1) P.config.Jp i

end SqrtDiffusion.CurrentUpper.SourceQueryProblem
