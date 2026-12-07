import SqrtDiffusion.November.CorrectedDriverFisherProduct
import SqrtDiffusion.November.CorrectedDriverStoppedEnergy

set_option warningAsError true
set_option maxHeartbeats 1200000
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

def pathFisherSample (u : ℝ) (ω : Ω) : FisherSample ι :=
  let x := reverseSolutionPath π₀ hD hm ep.le hab ω
  (forcingExtension hab x (a+u),∫ v in 0..u,sqrt (covarianceEnergy π₀ (a+v) (forcingExtension hab x (a+v))),
    pathCovector π₀ hD hm ep e1 hab u x)

theorem pathFisherSample_measurable (u : ℝ) : Measurable (pathFisherSample π₀ hD hm ep e1 hab u) := by
  let X := reverseSolutionPath π₀ hD hm ep.le hab
  let Z := fun v (ω : Ω) => forcingExtension hab (X ω) (a+v)
  let F := fun v ω => sqrt (covarianceEnergy π₀ (a+v) (Z v ω))
  have mx : Measurable X := measurable_reverseSolutionPath π₀ hD hm ep.le hab
  have tm : Continuous (fun p : ℝ×Ω => a+p.1) := continuous_const.add continuous_fst
  have cx : Continuous X := continuous_reverseSolutionPath π₀ hD hm ep.le hab
  let ev : VectorPath a b ι × Icc a b → E := fun y => y.1 y.2
  have ce : Continuous ev := continuous_eval
  have cp : Continuous (fun p : ℝ×Ω => (X p.2,projIcc a b hab (a+p.1))) :=
    (cx.comp continuous_snd).prodMk (continuous_projIcc.comp tm)
  have cz : Continuous Z.uncurry := ce.comp cp
  have cf : Continuous F.uncurry := by
    change Continuous ((fun p : ℝ×E => sqrt (covarianceEnergy π₀ p.1 p.2)) ∘ fun p : ℝ×Ω => (a+p.1,Z p.1 p.2))
    exact (occupation_continuous_F π₀ (memLp_prior_of_nn_moment π₀ hm)).comp (tm.prodMk cz)
  have mz : Measurable (Z u) := by
    change Measurable (Z.uncurry ∘ fun ω : Ω => (u,ω))
    exact cz.measurable.comp (measurable_const.prodMk measurable_id)
  have mW : Measurable (fun ω : Ω => pathCovector π₀ hD hm ep e1 hab u (X ω)) := by
    change Measurable ((pathCovector π₀ hD hm ep e1 hab).uncurry ∘ fun ω : Ω => (u,X ω))
    exact (pathCovector_measurable π₀ hD hm ep e1 hab).comp (measurable_const.prodMk mx)
  exact mz.prodMk ((measurable_covariance_occupation F cf.measurable u).prodMk mW)

open FisherSample

/-- The Fisher inequality for a deterministic interior row of the original
path. The remaining single-row L¹ cost is obtained for a.e. time by Fubini
from physical_stopped_energy. -/
theorem physical_fisher_row {u rate q : ℝ} (hu : 0<u) (hu' : u≤b-a) (hr : 0≤rate) (hq : 0≤q) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let O := pathFisherSample π₀ hD hm ep e1 hab u
    let Y := energy π₀ (a+u) rate q
    let J := fisher π₀ (a+u) rate q
    let B := cost π₀ (a+u) η rate q
    Integrable (B ∘ O) P →
      (1-η)^2*(∫ ω,Y (O ω) ∂P)/2-(∫ ω,B (O ω) ∂P)/8≤(1-η)^2*(∫ ω,J (O ω) ∂P) := by
  intro P O Y J B iB
  let t : Icc a b := ⟨a+u,by linarith,by linarith⟩
  let N := (vectorPathLaw t.2.1 ι).map (centeredWiener t.2.1)
  let Q := outputLaw π₀ t
  let S := frozenWeightMass π₀ hD hm ep.le e1 t.2.1
  let w := frozenPrefixCovector π₀ hD hm ep.le e1 t.2.1
  let o := fun p : C(I,E) × E => (p.2,S (p.2,p.1),w (p.2,p.1))
  let _ : IsProbabilityMeasure N := by dsimp only [N];infer_instance
  have m1 : Measurable O := pathFisherSample_measurable π₀ hD hm ep e1 hab u
  have m2 : Measurable o := measurable_snd.prodMk
    (((frozenWeightMass_measurable π₀ hD hm ep.le e1 t.2.1).comp measurable_swap).prodMk
    ((frozenPrefixCovector_measurable π₀ hD hm ep.le e1 t.2.1).comp measurable_swap))
  have hist := physical_fisher_observation_law π₀ hD hm ep e1 hab t (by dsimp [t];linarith)
  have law : P.map O=(N.prod Q).map o := by
    refine Eq.trans ?_ hist
    congr 1
    funext ω
    let y := reverseSolutionPath π₀ hD hm ep.le hab ω
    let g := fun r : ℝ => (∫ v in 0..r,sqrt (covarianceEnergy π₀ (a+v) (forcingExtension hab y (a+v))),pathCovector π₀ hD hm ep e1 hab r y)
    exact Prod.ext (forcingExtension_of_mem hab y t.2) (congrArg g (add_sub_cancel_left a u).symm)
  have transfer (f : FisherSample ι→ℝ) (mf : Measurable f) :
      (∫ ω,f (O ω) ∂P)=(∫ p,f (o p) ∂N.prod Q) := by
    rw [←integral_map m1.aemeasurable mf.aestronglyMeasurable,law,integral_map m2.aemeasurable mf.aestronglyMeasurable]
  have md := marks_measurable π₀ (memLp_prior_of_nn_moment π₀ hm) (a+u) η rate q
  have mapped := (integrable_map_measure md.2.2.1.aestronglyMeasurable m1.aemeasurable).mpr iB
  rw [law] at mapped
  have ix := (integrable_map_measure md.2.2.1.aestronglyMeasurable m2.aemeasurable).mp mapped
  rw [transfer Y md.1,transfer B md.2.2.1,transfer J md.2.1]
  exact fisher_independent_row π₀ hD hm ep.le e1 t.2.1 N hr hq ix

end SqrtDiffusion.November.CorrectedDriver
