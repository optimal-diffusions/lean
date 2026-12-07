import SqrtDiffusion.November.CorrectedDriverFrozenFlow
import SqrtDiffusion.November.PrefixPhysicalSpeed

set_option warningAsError true
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

/-- Covariance mass along a backward path parametrized on [0,1]. -/
def unitMass (a b : ℝ) (x : C(I,E)) : ℝ := (b-a) *
  ∫ r in (0:ℝ)..1, sqrt (covarianceEnergy π₀ (b-(b-a)*r) (forcingExtension zero_le_one x r))

theorem unitMass_continuous (h₂ : MemLp id 2 π₀) (a b : ℝ) : Continuous (unitMass π₀ a b) := by
  let f := fun (x : C(I,E)) (r : ℝ) => sqrt (covarianceEnergy π₀ (b-(b-a)*r) (forcingExtension zero_le_one x r))
  have ce : Continuous (fun p : C(I,E) × ℝ => p.1 (projIcc (0:ℝ) 1 zero_le_one p.2)) :=
    continuous_fst.eval ((show Continuous (projIcc (0:ℝ) 1 zero_le_one) from continuous_projIcc).comp continuous_snd)
  have tm : Continuous (fun p : C(I,E) × ℝ => b-(b-a)*p.2) := continuous_const.sub (continuous_const.mul continuous_snd)
  have cf := (occupation_continuous_F π₀ h₂).comp (tm.prodMk ce)
  change Continuous f.uncurry at cf
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=f) cf 0 1)

theorem unitMass_reversal (hab : a≤b) (x : VectorPath a b ι) :
    unitMass π₀ a b (x.comp (reversedClock hab)) =
      ∫ u in a..b,sqrt (covarianceEnergy π₀ u (forcingExtension hab x u)) := by
  let T := b-a
  let g := fun u => sqrt (covarianceEnergy π₀ u (forcingExtension hab x u))
  let y := x.comp (reversedClock hab)
  change T*(∫ r in (0:ℝ)..1,sqrt (covarianceEnergy π₀ (b-T*r) (forcingExtension zero_le_one y r)))=_
  calc
    _=T • ∫ r in (0:ℝ)..1,g (b-T*r) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr;rw [uIcc_of_le zero_le_one] at hr
      have mem : b-T*r ∈ Icc a b := (reversedClock hab ⟨r,hr⟩).2
      dsimp only [g]
      rw [forcingExtension_of_mem _ _ hr,forcingExtension_of_mem _ _ mem]
      rfl
    _ = _ := by
      rw [intervalIntegral.smul_integral_comp_mul_left (fun v => g (b-v)) T,
        mul_zero,mul_one,intervalIntegral.integral_comp_sub_left,sub_zero,show b-T=a by dsimp [T];ring]

/-- Law of the endpoint together with the whole reversed physical prefix.
The second law is a strong solution with an independently sampled endpoint and driver. -/
theorem prefix_frozen_flow_law {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (e1 : η≤1) (hab : a≤b) (t : Icc a b) (ht : a<t.val) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let X := reverseSolutionPath π₀ hD hm ep.le hab
    let Q := (outputLaw π₀ t.val).prod ((vectorPathLaw t.2.1 ι).map (centeredWiener t.2.1))
    P.map (fun w => (X w t,(forcingRestriction le_rfl t.2.2 (X w)).comp (reversedClock t.2.1))) =
      Q.map (fun p => (p.1,frozenSolve π₀ hD hm ep.le e1 t.2.1 p.1 p.2)) := by
  intro P X Q
  let obs := fun w => (X w t,prefixDriver π₀ hD hm ep.le hab t w)
  let fx := fun p : E × C(I,E) => (p.1,frozenSolve π₀ hD hm ep.le e1 t.2.1 p.1 p.2)
  have mX : Measurable X := measurable_reverseSolutionPath π₀ hD hm ep.le hab
  have md : Measurable (fun w : Ω => prefixDriver π₀ hD hm ep.le hab t w) := by
    apply (driverFromPath_measurable π₀ _ η t.2.1).comp
    exact (continuous_forcingRestriction le_rfl t.2.2).measurable.comp mX
  have mo : Measurable obs := ((ContinuousMap.measurable_eval t).comp mX).prodMk md
  have eq (w : Ω) := frozenSolve_recovers_path π₀ hD hm ep e1 t.2.1 (forcingRestriction le_rfl t.2.2 (X w))
  have pair : (fun w => (X w t,(forcingRestriction le_rfl t.2.2 (X w)).comp (reversedClock t.2.1)))=fx ∘ obs := by
    funext w
    exact Prod.ext rfl (eq w).symm
  rw [pair,←Measure.map_map (measurable_fst.prodMk (frozenSolve_measurable π₀ hD hm ep.le e1 t.2.1)) mo]
  exact congrArg (Measure.map fx) (prefix_joint_law π₀ hD hm ep hab t ht)

/-- Law transfer for the precise endpoint and the prefix mass used by the
clipped exponential Fisher weight, under the original full-run probability. -/
theorem prefix_frozen_mass_law {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (e1 : η≤1) (hab : a≤b) (t : Icc a b) (ht : a<t.val) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let X := reverseSolutionPath π₀ hD hm ep.le hab
    let Q := (outputLaw π₀ t.val).prod ((vectorPathLaw t.2.1 ι).map (centeredWiener t.2.1))
    P.map (fun w => (X w t,∫ u in a..t.val,sqrt (covarianceEnergy π₀ u (forcingExtension hab (X w) u)))) =
      Q.map (fun p => (p.1,unitMass π₀ a t (frozenSolve π₀ hD hm ep.le e1 t.2.1 p.1 p.2))) := by
  intro P X Q
  let obs := fun w => (X w t,(forcingRestriction le_rfl t.2.2 (X w)).comp (reversedClock t.2.1))
  let fx := fun p : E × C(I,E) => (p.1,frozenSolve π₀ hD hm ep.le e1 t.2.1 p.1 p.2)
  let ev := fun p : E × C(I,E) => (p.1,unitMass π₀ a t p.2)
  have mX : Measurable X := measurable_reverseSolutionPath π₀ hD hm ep.le hab
  have mo : Measurable obs := by
    apply ((ContinuousMap.measurable_eval t).comp mX).prodMk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro r
    exact (ContinuousMap.measurable_eval (earlier t (reversedClock t.2.1 r))).comp mX
  have mf : Measurable fx := measurable_fst.prodMk (frozenSolve_measurable π₀ hD hm ep.le e1 t.2.1)
  have me : Measurable ev := measurable_fst.prodMk ((unitMass_continuous π₀ (memLp_prior_of_nn_moment π₀ hm) a t).measurable.comp measurable_snd)
  have point (w : Ω) :
      unitMass π₀ a t (obs w).2=∫ u in a..t.val,sqrt (covarianceEnergy π₀ u (forcingExtension hab (X w) u)) := by
    rw [show (obs w).2=(forcingRestriction le_rfl t.2.2 (X w)).comp (reversedClock t.2.1) from rfl,
      unitMass_reversal]
    apply intervalIntegral.integral_congr
    intro r hr;rw [uIcc_of_le t.2.1] at hr
    dsimp only
    rw [forcingExtension_of_mem _ _ hr,forcingExtension_of_mem _ _ (show r∈Icc a b from ⟨hr.1,hr.2.trans t.2.2⟩)]
    rfl
  have eq := congrArg (Measure.map ev) (prefix_frozen_flow_law π₀ hD hm ep e1 hab t ht)
  change (P.map obs).map ev=(Q.map fx).map ev at eq
  rw [Measure.map_map me mo,Measure.map_map me mf] at eq
  convert eq using 2
  · funext w;exact Prod.ext rfl (point w).symm
  · rfl

end SqrtDiffusion.November.CorrectedDriver
