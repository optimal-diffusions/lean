import SqrtDiffusion.CurrentUpper.SourceQueryKernelUnique
import SqrtDiffusion.CurrentUpper.SourceAuxiliaryFamily
import SqrtDiffusion.CurrentUpper.SourceSiteSelection

/-! At every allowed source address the native finite-data kernels and
original query problem have exactly the same physical parameters and fields. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.SourceSiteProblem
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Algorithm.UniformDyadicSelector
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceSiteProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 800000 in
theorem correctorKernel_atLength_eq_native (hm : 0<P.config.m) (hr : 2*P.config.r^2≤P.config.m)
    (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    sourceFiniteAddressKernel P.config P.gridSetup.time P.gridSetup.count hm hr P.score P.score_measurable (P.site,j)=
      (P.atLength j hj).localCorrectorKernel := by
  let Q:=P.atLength j hj
  change sourceFiniteCorrectorKernel Q.mesh Q.weights Q.cells Q.s (Q.config.eta*Q.h/Q.config.Ca)
    Q.eta ((sourceProgramConfig Q.config).localRadius Q.h) Q.h Q.hh.le Q.weights_continuous
    Q.config.order Q.score Q.score_measurable=Q.localCorrectorKernel
  rw [←Q.tilt_eq_native,Q.radius_eq_native,Q.depth_eq_native]
  rfl

set_option maxHeartbeats 800000 in
theorem auxiliaryDrift_atLength_eq_native (hm : 0<P.config.m) (hr : 2*P.config.r^2≤P.config.m)
    (j : Level (P.parameters.scaleCount d))
    (hj : Allowed (P.parameters.gridCount d) (P.parameters.scaleCount d) P.site.val j.val) :
    sourceAddressAuxiliaryDrift prior P.config hm hr P.score (P.site,j)=(P.atLength j hj).localAuxiliaryDrift := by
  let Q:=P.atLength j hj
  change sourceAuxiliaryDrift prior Q.s Q.eta ((sourceProgramConfig Q.config).localRadius Q.h)
    (sourceFiniteForce Q.mesh Q.weights Q.cells Q.s (Q.config.eta*Q.h/Q.config.Ca) Q.eta Q.score) Q.score=
      Q.localAuxiliaryDrift
  rw [←Q.tilt_eq_native,Q.radius_eq_native]
  rfl

end SqrtDiffusion.CurrentUpper.SourceSiteProblem
