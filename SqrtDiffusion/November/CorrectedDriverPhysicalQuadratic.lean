import SqrtDiffusion.November.CorrectedDriverQuadratic
import SqrtDiffusion.Diffusion.BrownianQuadraticSum
import SqrtDiffusion.Diffusion.ReverseAdapted
import SqrtDiffusion.Channel.MomentDomination

set_option warningAsError true
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped InnerProductSpace ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

set_option maxHeartbeats 150000
private theorem measurable_slice {W Z Y : Type*} [MeasurableSpace W] [MeasurableSpace Z] [MeasurableSpace Y]
    (K : ℝ × Z → Y) (k : Measurable K) (t : ℝ) (X : W → Z) (mx : Measurable X) :
    Measurable (fun w => K (t,X w)) := k.comp (measurable_const.prodMk mx)

private theorem measurable_covariance_at_start {W : Type*} [MeasurableSpace W]
    (π₀ : Measure E) [IsProbabilityMeasure π₀] (t M : ℝ) (X : W → E) (hX : Measurable X) :
    Measurable (fun w => clipOp M (posteriorCovariance π₀ t (X w))) := by
  let K : ℝ × E → E →L[ℝ] E := fun p => posteriorCovariance π₀ p.1 p.2
  have mk : Measurable K := measurable_posteriorCovariance π₀
  have cov := measurable_slice K mk t X hX
  exact (measurable_clipOp (ι:=ι) M).comp cov

/-- Physical channel start, true covariance, and all events in the Brownian prefix. -/
theorem physical_covariance_setIntegral (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) {s t : Icc a b} (hst : s≤t) {M : ℝ} (hM : 0≤M)
    (S : Set (E × VectorPath a b ι))
    (hS : MeasurableSet[brownianHistoryFiltration (H:=E) (ι:=ι) hab s] S) :
    (∫ ω in S,quadratic (H:=E) (ι:=ι)
      (fun w => clipOp M (posteriorCovariance π₀ s
        (reverseHistoryValue π₀ hD hm hη hab (id : E→E) s w))) s t ω
      ∂(outputLaw π₀ a).prod (vectorPathLaw hab ι))=0 := by
  let F := brownianHistoryFiltration (H:=E) (ι:=ι) hab s
  let X := reverseHistoryValue π₀ hD hm hη hab (id : E→E) s
  have mx : Measurable[F] X := adapted_reverseHistoryValue π₀ hD hm hη hab (id : E→E) measurable_id s
  let A (w : E × VectorPath a b ι) := clipOp M (posteriorCovariance π₀ s (X w))
  have mA : Measurable[F] A := @measurable_covariance_at_start ι _ _ F π₀ _ s M X mx
  exact quadratic_setIntegral (H:=E) (ι:=ι) hab (outputLaw π₀ a) hst A mA hM
    (fun w => clipOp_bound (ι:=ι) hM (posteriorCovariance π₀ s (X w))) hS

end SqrtDiffusion.November.CorrectedDriver
