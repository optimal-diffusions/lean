import SqrtDiffusion.CurrentUpper.SourceQueryKernelUnique
import SqrtDiffusion.CurrentUpper.SourceAuxiliaryKL

/-! The same fixed every-label auxiliary kernel has exact-to-auxiliary
endpoint KL bounded by the original conditional score energy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace SqrtDiffusion.CurrentUpper.SourceQueryProblem
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
variable {S : SourceProbabilityCalibration} {d : ℕ}
variable {prior : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure prior]
variable (P : SourceQueryProblem S d prior)
local notation "X" => EuclideanSpace ℝ (Fin d)

def exactScoreEnergy (l : P.KernelLabels) : ℝ≥0∞:=
  ∫⁻ w,pathDriftEnergy (fun t y => SqrtDiffusion.Oracle.normalizedField P.score (P.s+t) y)
    (fun t y => Channel.posteriorMean prior (P.s+t) y) w
    ∂(localExactBase (ι:=Fin d) P.s P.h P.hh.le).map
      (localExactState prior P.hDprior P.moment P.heta.le P.hh.le l.1)

set_option maxHeartbeats 800000 in
theorem auxiliaryKernel_KL (K : Kernel P.KernelLabels X) (hK : P.IdentifiesAuxiliary K) (l : P.KernelLabels) :
    klDiv (reverseTransitionKernel (a:=P.s) (b:=P.s+P.h) prior P.hDprior P.moment P.heta.le
      (le_add_of_nonneg_right P.hh.le) l.1) (K l)≤ENNReal.ofReal (1/P.eta)*P.exactScoreEnergy l:=by
  have hinc : Measurable (fun p : P.KernelLabels×Icc (0:ℝ) P.h => (p.1,(p.2:ℝ))):=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  have hforce:= (measurable_sourceFiniteForce (NP:=P.nodeCount) P.mesh P.weights P.cells P.s P.tilt P.eta
    P.weights_continuous P.score P.score_measurable).comp hinc
  have hR : 0≤256*P.tolerance:=by unfold tolerance; positivity
  obtain ⟨nu,B,hB⟩:=sourceAuxiliaryDrift_weak_exists prior P.hDprior P.moment P.heta P.hh.le hR
    P.localForce hforce P.score P.score_measurable Prod.fst l
  have hF:=localExactState_isWeak (s:=P.s) prior P.hDprior P.moment P.heta.le P.hh.le l.1
  have H:=sourceAuxiliary_endpoint_KL prior P.moment P.heta hR P.s P.localForce hforce
    P.score P.score_measurable l l.1 hF hB
  have hendpoint : (localExactBase (ι:=Fin d) P.s P.h P.hh.le).map
      (fun w => localExactState prior P.hDprior P.moment P.heta.le P.hh.le l.1 w ⟨P.h,P.hh.le,le_rfl⟩)=
      reverseTransitionKernel (a:=P.s) (b:=P.s+P.h) prior P.hDprior P.moment P.heta.le
        (le_add_of_nonneg_right P.hh.le) l.1:=
    (Measure.map_map (ContinuousMap.measurable_eval _) hF.measurable).symm.trans
      (localExactState_endpoint prior P.hDprior P.moment P.heta.le P.hh.le l.1)
  rw [hendpoint,←hK l nu B _ hB] at H
  have heta:=P.heta
  have hc : ENNReal.ofReal (1/(4*P.eta))*ENNReal.ofReal ((1+P.eta)^2)≤ENNReal.ofReal (1/P.eta):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _≤(1/(4*P.eta))*4:=mul_le_mul_of_nonneg_left (by nlinarith [P.heta_one,P.heta]) (by positivity)
      _=1/P.eta:=by field_simp
  exact H.trans (mul_le_mul' hc le_rfl)

end SqrtDiffusion.CurrentUpper.SourceQueryProblem
