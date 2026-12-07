import SqrtDiffusion.November.CorrectedDriverPathObservation

set_option warningAsError true
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

def earlier (t : Icc a b) (s : Icc a t.val) : Icc a b := ⟨s.val,s.2.1,s.2.2.trans t.2.2⟩

def prefixDriver {D η : ℝ} (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0≤η) (hab : a≤b) (t : Icc a b) (w : Ω) : C(I,E) :=
  driverFromPath π₀ (memLp_prior_of_nn_moment π₀ hm) η t.2.1
    (forcingRestriction le_rfl t.2.2 (reverseSolutionPath π₀ hD hm ep hab w))

/-- Under the original full-run probability measure, the spatial endpoint
and the corrected backward driver on every nonempty deterministic prefix
have the product channel–Wiener law. -/
theorem prefix_joint_law {D η : ℝ} (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (hab : a≤b) (t : Icc a b) (ht : a<t.val) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let X := reverseSolutionPath π₀ hD hm ep.le hab
    P.map (fun w => (X w t,prefixDriver π₀ hD hm ep.le hab t w)) =
      (outputLaw π₀ t.val).prod ((vectorPathLaw t.2.1 ι).map (centeredWiener t.2.1)) := by
  intro P X
  let Y := reverseSolutionPath π₀ hD hm ep.le t.2.1
  let Q := prefixObservation (H:=E) (ι:=ι) t
  let e : Icc a t.val := ⟨t.val,t.2.1,le_rfl⟩
  let R := driverFromPath π₀ (memLp_prior_of_nn_moment π₀ hm) η t.2.1
  let obs := fun z => (Y z e,R (Y z))
  have mY : Measurable Y := measurable_reverseSolutionPath π₀ hD hm ep.le t.2.1
  have mo : Measurable obs := ((ContinuousMap.measurable_eval e).comp mY).prodMk
    ((driverFromPath_measurable π₀ _ η t.2.1).comp mY)
  have eq : (fun w => (X w t,prefixDriver π₀ hD hm ep.le hab t w))=obs ∘ Q := by
    funext w
    apply Prod.ext
    · exact reverseHistoryValue_prefix π₀ hD hm ep.le hab id t w
    · exact congrArg R (reverseSolutionPath_past π₀ hD hm ep.le t.2.1 t.2.2 w.1 w.2)
  have law : P.map Q=(outputLaw π₀ a).prod (vectorPathLaw t.2.1 ι) := brownianHistory_prefix_law hab (outputLaw π₀ a) t
  rw [eq,←Measure.map_map mo (show Measurable Q from measurable_prefixObservation t),law]
  exact joint_driver_law π₀ hD hm ep ht

/-- Pointwise identification with the signed standard-noise increment read
from the full original forward Wiener sample, including the score correction. -/
theorem prefixDriver_eq_increment {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η)
    (hab : a≤b) (t : Icc a b) (w : Ω) (r : I) :
    prefixDriver π₀ hD hm ep.le hab t w r =
      increment π₀ hD hm ep.le hab w (earlier t (reversedClock t.2.1 r)) t := by
  let Q := prefixObservation (H:=E) (ι:=ι) t w
  let X := reverseSolutionPath π₀ hD hm ep.le hab w
  let Y := reverseSolutionPath π₀ hD hm ep.le t.2.1 Q
  let s := reversedClock t.2.1 r
  let e : Icc a t.val := ⟨t.val,t.2.1,le_rfl⟩
  have cut : forcingRestriction le_rfl t.2.2 X=Y :=
    reverseSolutionPath_past π₀ hD hm ep.le t.2.1 t.2.2 _ _
  rw [prefixDriver,show forcingRestriction le_rfl t.2.2 (reverseSolutionPath π₀ hD hm ep.le hab w)=Y from cut]
  have eq := driverFromPath_physical π₀ hD hm ep t.2.1 Q r
  apply eq.trans
  have ext (v : ℝ) (hv : v∈Icc s.val t.val) : forcingExtension t.2.1 Y v=forcingExtension hab X v := by
    have small : v∈Icc a t.val := ⟨s.2.1.trans hv.1,hv.2⟩
    have large : v∈Icc a b := ⟨small.1,small.2.trans t.2.2⟩
    rw [←cut,forcingExtension_of_mem _ _ small,forcingExtension_of_mem _ _ large]
    rfl
  have integ : (∫ v in s.val..t.val,posteriorMean π₀ v (forcingExtension t.2.1 Y v)-forcingExtension t.2.1 Y v) =
      ∫ v in s.val..t.val,posteriorMean π₀ v (forcingExtension hab X v)-forcingExtension hab X v := by
    apply intervalIntegral.integral_congr
    intro v hv;dsimp only;rw [ext v (uIcc_of_le s.2.2 ▸ hv)]
  change -(w.2 t-w.2 (earlier t s))-sqrt (2*η) •
    (∫ v in s.val..t.val,posteriorMean π₀ v (forcingExtension t.2.1 Y v)-forcingExtension t.2.1 Y v) =
    -(w.2 t-w.2 (earlier t s))-sqrt (2*η) •
    (∫ v in s.val..t.val,posteriorMean π₀ v (forcingExtension hab X v)-forcingExtension hab X v)
  rw [integ]

end SqrtDiffusion.November.CorrectedDriver
