import DiffusionLower.CurrentManuscript.OccupationFrozenClippedAE
import SqrtDiffusion.November.CorrectedDriverFisherMark

/-! Literal unscaled weighted spatial integration by parts for the actual frozen history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 650000

theorem occupation_frozen_weighted_stein (μ : Measure E) [IsProbabilityMeasure μ]
    {D₀ η a b rate q : ℝ} (hD₀ : 0≤D₀)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D₀)
    (hη : 0≤η) (hηlt : η<1) (hab : a≤b) (ξ : C(unitInterval,E))
    (hr : 0≤rate) (hq : 0≤q) :
    let S := fun z => frozenWeightMass μ hD₀ hm hη hηlt.le hab (z,ξ)
    let w := fun z => frozenPrefixCovector μ hD₀ hm hη hηlt.le hab (z,ξ)
    let W := fun z => exp (min (rate*S z) (3*q))
    let slope := fun z => if rate*S z<3*q then rate*exp (rate*S z) else 0
    let cost := fun z => (if rate*S z<3*q then rate^2*W z else 0)*
      ⟪w z,posteriorCovariance μ b z (w z)⟫_ℝ
    let cross := fun z => slope z*⟪w z,posteriorSteinVector μ b z⟫_ℝ
    Integrable cost (outputLaw μ b) →
      Integrable cross (outputLaw μ b) ∧
      (∫z,W z*covarianceEnergy μ b z ∂outputLaw μ b)=
        (∫z,W z*(posteriorFisherInformation μ b z-operatorTrace (posteriorCovariance μ b z)) ∂outputLaw μ b)-
          (∫z,cross z ∂outputLaw μ b) := by
  intro S w W slope cost cross iCost
  let Q := outputLaw μ b
  let c := (1-η)^2
  have hc : 0<c := sq_pos_of_pos (sub_pos.2 hηlt)
  have hμ := memLp_prior_of_nn_moment μ hm
  let obs : E → FisherSample ι := fun z => (z,S z,w z)
  have mS : Measurable S := by
    change Measurable (frozenWeightMass μ hD₀ hm hη hηlt.le hab ∘ fun z : E => (z,ξ))
    exact (frozenWeightMass_measurable μ hD₀ hm hη hηlt.le hab).comp (measurable_id.prodMk measurable_const)
  have mw : Measurable w := by
    change Measurable (frozenPrefixCovector μ hD₀ hm hη hηlt.le hab ∘ fun z : E => (z,ξ))
    exact (frozenPrefixCovector_measurable μ hD₀ hm hη hηlt.le hab).comp (measurable_id.prodMk measurable_const)
  have mo : Measurable obs := measurable_id.prodMk (mS.prodMk mw)
  have mW : Measurable W := ((measurable_const.mul mS).min measurable_const).exp
  have iJ : Integrable (fun z => W z*posteriorFisherInformation μ b z) Q :=
    (integrable_posteriorFisherInformation μ b).bdd_mul mW.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (exp_pos _).le).le.trans
        (exp_le_exp.2 (min_le_right _ _)))
  have mCross : Measurable cross := by
    have hh := (FisherSample.marks_measurable μ hμ b 0 rate (3*q/2)).2.2.2.comp mo
    have hEq : FisherSample.cross μ b 0 rate (3*q/2) ∘ obs=cross := by
      funext z
      simp only [FisherSample.cross,FisherSample.slope,Function.comp_apply,obs,cross,slope,
        sub_zero,one_pow,one_mul,show 2*(3*q/2)=3*q by ring]
    rw [hEq] at hh
    exact hh
  have hCross z : ‖cross z‖≤W z*posteriorFisherInformation μ b z+cost z/4 := by
    have hh := FisherSample.cross_bound μ hμ b 0 rate (3*q/2) (obs z)
    simpa only [FisherSample.cross,FisherSample.slope,FisherSample.fisher,
      FisherSample.cost,FisherSample.weight,sub_zero,one_pow,one_mul,
      show 2*(3*q/2)=3*q by ring] using hh
  have iCross : Integrable cross Q := (iJ.add (iCost.div_const 4)).mono' mCross.aestronglyMeasurable
    (ae_of_all _ hCross)
  have iScaled : Integrable (fun z => c*slope z*⟪w z,posteriorSteinVector μ b z⟫_ℝ) Q := by
    apply (iCross.const_mul c).congr
    filter_upwards [] with z
    change c*(slope z*⟪w z,posteriorSteinVector μ b z⟫_ℝ)=_
    ring
  have hh := frozen_fisher_slice μ hD₀ hm hη hηlt.le hab ξ hr (by positivity : 0≤3*q/2)
    (by simpa only [show 2*(3*q/2)=3*q by ring] using iScaled)
  simp only [show 2*(3*q/2)=3*q by ring] at hh
  change (∫z,c*W z*covarianceEnergy μ b z ∂Q)=
    (∫z,c*W z*(posteriorFisherInformation μ b z-operatorTrace (posteriorCovariance μ b z)) ∂Q)-
      (∫z,c*slope z*⟪w z,posteriorSteinVector μ b z⟫_ℝ ∂Q) at hh
  simp_rw [mul_assoc] at hh
  rw [integral_const_mul,integral_const_mul,integral_const_mul] at hh
  refine ⟨iCross,?_⟩
  apply (mul_left_cancel₀ hc.ne')
  change c*(∫z,W z*covarianceEnergy μ b z ∂Q)=c*((∫z,W z*(posteriorFisherInformation μ b z-
    operatorTrace (posteriorCovariance μ b z)) ∂Q)-(∫z,cross z ∂Q))
  change c*(∫z,W z*covarianceEnergy μ b z ∂Q)=c*(∫z,W z*(posteriorFisherInformation μ b z-
    operatorTrace (posteriorCovariance μ b z)) ∂Q)-c*(∫z,cross z ∂Q) at hh
  nlinarith only [hh]

end DiffusionLower.CurrentManuscript
