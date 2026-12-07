import SqrtDiffusion.November.CorrectedDriverPathEnergy
import SqrtDiffusion.November.CorrectedDriverFisherSlice

set_option warningAsError true
set_option maxHeartbeats 1100000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0<η) (e1 : η≤1) (hab : a≤b)

theorem frozenMass_at_prefix (x : VectorPath a b ι) (t : Icc a b) :
    let cut := forcingRestriction le_rfl t.2.2 x
    let ξ := driverFromPath π₀ (memLp_prior_of_nn_moment π₀ hm) η t.2.1 cut
    frozenWeightMass π₀ hD hm ep.le e1 t.2.1 (x t,ξ) =
      ∫ v in (0:ℝ)..(t.val-a),sqrt (covarianceEnergy π₀ (a+v) (forcingExtension hab x (a+v))) := by
  intro cut ξ
  have recover :=  frozenSolve_recovers_path π₀ hD hm ep e1 t.2.1 cut
  change unitMass π₀ a t (frozenSolve π₀ hD hm ep.le e1 t.2.1 (cut ⟨t,t.2.1,le_rfl⟩) ξ)=_
  rw [recover,unitMass_reversal]
  let g := fun u => sqrt (covarianceEnergy π₀ u (forcingExtension hab x u))
  change _=∫ v in (0:ℝ)..(t.val-a),g (a+v)
  rw [intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]
  apply intervalIntegral.integral_congr
  intro v hv;rw [uIcc_of_le t.2.1] at hv
  dsimp only [g]
  rw [forcingExtension_of_mem _ _ hv,forcingExtension_of_mem _ _ (show v∈Icc a b from ⟨hv.1,hv.2.trans t.2.2⟩)]
  rfl

/-- Same-law transfer for the complete triple used by localized spatial
Stein, keeping the original path, physical mass, and moving covector together. -/
theorem physical_fisher_observation_law (t : Icc a b) (ht : a<t.val) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let X := reverseSolutionPath π₀ hD hm ep.le hab
    let N := (vectorPathLaw t.2.1 ι).map (centeredWiener t.2.1)
    let S := frozenWeightMass π₀ hD hm ep.le e1 t.2.1
    let V := frozenPrefixCovector π₀ hD hm ep.le e1 t.2.1
    P.map (fun w => (X w t,∫ v in (0:ℝ)..(t.val-a),sqrt (covarianceEnergy π₀ (a+v) (forcingExtension hab (X w) (a+v))),
      pathCovector π₀ hD hm ep e1 hab (t.val-a) (X w))) =
      (N.prod (outputLaw π₀ t)).map (fun p => (p.2,S (p.2,p.1),V (p.2,p.1))) := by
  intro P X N S V
  let Q := outputLaw π₀ t
  let o := fun w => (X w t,prefixDriver π₀ hD hm ep.le hab t w)
  let f := fun p : E × C(I,E) => (p.1,S p,V p)
  have ms : Measurable S := frozenWeightMass_measurable π₀ hD hm ep.le e1 t.2.1
  have mv : Measurable V := frozenPrefixCovector_measurable π₀ hD hm ep.le e1 t.2.1
  have mf : Measurable f := measurable_fst.prodMk (ms.prodMk mv)
  have mx : Measurable X := measurable_reverseSolutionPath π₀ hD hm ep.le hab
  have md : Measurable (prefixDriver π₀ hD hm ep.le hab t) := by
    apply (driverFromPath_measurable π₀ _ η t.2.1).comp
    exact (continuous_forcingRestriction le_rfl t.2.2).measurable.comp mx
  have mo : Measurable o := ((ContinuousMap.measurable_eval t).comp mx).prodMk md
  have grad (w : Ω) : pathCovector π₀ hD hm ep e1 hab (t.val-a) (X w)=V (o w) := by
    let val := fun u : Icc a b => frozenPrefixCovector π₀ hD hm ep.le e1 u.2.1
      (X w u,prefixDriver π₀ hD hm ep.le hab u w)
    change val (projIcc a b hab (a+(t.val-a)))=val t
    apply congrArg val
    rw [add_sub_cancel,projIcc_of_mem _ t.2]
  have tr (w : Ω) := frozenMass_at_prefix π₀ hD hm ep e1 hab (X w) t
  have obs : (fun w => (X w t,∫ v in (0:ℝ)..(t.val-a),sqrt (covarianceEnergy π₀ (a+v) (forcingExtension hab (X w) (a+v))),
      pathCovector π₀ hD hm ep e1 hab (t.val-a) (X w)))=f ∘ o := by
    funext w
    exact Prod.ext rfl (Prod.ext (tr w).symm (grad w))
  rw [obs,←Measure.map_map mf mo,prefix_joint_law π₀ hD hm ep hab t ht]
  have sw : (N.prod Q).map Prod.swap=Q.prod N := Measure.measurePreserving_swap.map_eq
  change (Q.prod N).map f=(N.prod Q).map (f ∘ Prod.swap)
  rw [←Measure.map_map mf measurable_swap,sw]

end SqrtDiffusion.November.CorrectedDriver
