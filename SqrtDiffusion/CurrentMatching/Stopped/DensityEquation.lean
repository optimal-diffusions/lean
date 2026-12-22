import SqrtDiffusion.Channel.PosteriorTime
import SqrtDiffusion.Diffusion.ReverseDriftRegularity
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The classical density equations for the actual globally normalized Gaussian
channel. Both the transport and diffusion terms use spatial Fréchet derivatives. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem hasFDerivAt_outputDensity_spatial (hp : MemLp (id : E → E) 2 prior) (u : ℝ) (z : E) :
    HasFDerivAt (outputDensity prior u)
      (outputDensity prior u z • innerSL ℝ (posteriorMean prior u z-z)) z := by
  convert (hasFDerivAt_normalizer prior hp u z).const_mul (gaussianConstant ι) using 1 <;>
    first | rfl | simp only [outputDensity,smul_smul]

theorem gradient_outputDensity (hp : MemLp (id : E → E) 2 prior) (u : ℝ) (z : E) :
    gradient (outputDensity prior u) z=
      outputDensity prior u z • (posteriorMean prior u z-z) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_outputDensity_spatial prior hp u z using 1
  ext v
  simp

theorem differentiableAt_gradient_outputDensity (hp : MemLp (id : E → E) 2 prior) (u : ℝ) (z : E) :
    DifferentiableAt ℝ (gradient (outputDensity prior u)) z := by
  have H : gradient (outputDensity prior u)=
      fun y => outputDensity prior u y • (posteriorMean prior u y-y) :=
    funext (gradient_outputDensity prior hp u)
  rw [H]
  exact (hasFDerivAt_outputDensity_spatial prior hp u z).differentiableAt.smul
    ((hasFDerivAt_posteriorMean prior hp u z).differentiableAt.sub differentiableAt_id)

theorem reverseFlux_eq_transport_add_gradient (hp : MemLp (id : E → E) 2 prior) (eta u : ℝ) :
    (fun z => outputDensity prior u z • reverseDrift prior eta u z)=
      outputFlux prior u+eta • gradient (outputDensity prior u) := by
  funext z
  simp only [Pi.add_apply,Pi.smul_apply]
  rw [gradient_outputDensity prior hp u z]
  simp only [reverseDrift,outputFlux,smul_sub,smul_smul,
    add_smul,one_smul]
  module

theorem spatialDivergence_reverseFlux (hp : MemLp (id : E → E) 2 prior) (eta u : ℝ) (z : E) :
    spatialDivergence (fun y => outputDensity prior u y • reverseDrift prior eta u y) z=
      spatialDivergence (outputFlux prior u) z+
        eta*spatialDivergence (gradient (outputDensity prior u)) z := by
  rw [reverseFlux_eq_transport_add_gradient prior hp eta u]
  unfold spatialDivergence
  rw [fderiv_add (hasFDerivAt_outputFlux prior hp u z).differentiableAt
    ((differentiableAt_gradient_outputDensity prior hp u z).const_smul eta),
    fderiv_const_smul (differentiableAt_gradient_outputDensity prior hp u z),map_add,map_smul,
    smul_eq_mul]

theorem outputDensity_fokkerPlanck (hp : MemLp (id : E → E) 2 prior) (eta u : ℝ) (z : E) :
    deriv (fun v => outputDensity prior v z) u=
      -spatialDivergence (fun y => outputDensity prior u y • reverseDrift prior eta u y) z+
        eta*spatialDivergence (gradient (outputDensity prior u)) z := by
  rw [spatialDivergence_reverseFlux prior hp eta u z,outputDensity_continuity prior hp u z]
  ring

end SqrtDiffusion.CurrentMatching.Stopped
