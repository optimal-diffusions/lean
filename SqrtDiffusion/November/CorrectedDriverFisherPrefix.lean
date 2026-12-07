import SqrtDiffusion.November.CorrectedDriverFisherIntegrability
import SqrtDiffusion.November.CorrectedDriverPhysicalFisherRow

set_option warningAsError true
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η δ d q : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (e1 : η≤1) (hab : a<b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d) (hq : 2≤q)

include e1 hδ endTime hd hq

/-- Both identities on the implemented exact reverse path, including the
integrated frozen Fisher inequality, uniformly through full noise. -/
theorem physical_prefix_identities (t : ℝ) (ht : t∈Icc 0 (b-a)) :
    let f := rebuiltPhysicalFields π₀ hD hm ep.le hab.le (sqrt (1-1/64))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    f.PrefixIdentities P η (rebuiltRate (b-a) d q) q (4096*(d+q)) t := by
  intro f P
  let rate := rebuiltRate (b-a) d q
  let T := volume.restrict (Ioc 0 t)
  let μ := T.prod P
  let O := pathFisherSample π₀ hD hm ep e1 hab.le
  let E₂ := fun p : ℝ×Ω => f.weight rate q p.1 p.2*(f.speed p.1 p.2)^2
  let J := fun p : ℝ×Ω => f.weight rate q p.1 p.2*f.fisher p.1 p.2
  let B := fun p : ℝ×Ω => FisherSample.cost π₀ (a+p.1) η rate q (O p.1 p.2)
  have sc := rebuilt_frozen_side_conditions π₀ hab hδ endTime hd hq ht
  have q0 : 0≤q := by linarith only [hq]
  refine ⟨weighted_prefix π₀ hD hm ep e1 hab.le hδ endTime hd q0 sc.2.1.le t ht,?_⟩
  have iE : Integrable E₂ μ := integrable_weighted_speed_squared π₀ hD hm ep e1 hab hδ endTime hd hq ht
  have iJ : Integrable J μ := (rebuilt_prefix_integrability π₀ hD hm ep.le e1 hab.le
    (sqrt_pos.mpr (by norm_num : (0:ℝ)<1-1/64)) (sq_sqrt (by norm_num)) hδ endTime hd q0 sc.2.1.le ht
    (extended_channel_marginal π₀ hD hm ep hab.le)).1
  have stop := physical_stopped_energy π₀ hD hm ep e1 hab hδ endTime hd hq ht
  dsimp only at stop
  rw [uIoc_of_le ht.1] at stop
  have iB : Integrable B μ := stop.1
  have budget : (∫ p,B p ∂μ)≤3*rate*q*(4096*(d+q))*(∫ ω,f.weight rate q t ω ∂P) := by
    rw [integral_prod_symm B iB]
    have h : (∫ ω,(∫ u in 0..t,B (u,ω)) ∂P)≤3*rate*q*(4096*(d+q))*(∫ ω,f.weight rate q t ω ∂P) := stop.2
    simp_rw [intervalIntegral.integral_of_le ht.1] at h
    exact h
  have eqE (u : ℝ) : (fun ω => FisherSample.energy π₀ (a+u) rate q (O u ω))=fun ω => E₂ (u,ω) := by
    funext ω
    change _ = _*(sqrt (covarianceEnergy π₀ _ _))^2
    rw [sq_sqrt (covarianceEnergy_nonneg ..)]
    rfl
  let A := fun u => ∫ ω,E₂ (u,ω) ∂P
  let C := fun u => ∫ ω,B (u,ω) ∂P
  let G := fun u => ∫ ω,J (u,ω) ∂P
  have row : ∀ᵐ u ∂T, (1-η)^2*A u/2-C u/8≤(1-η)^2*G u := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t)),iB.prod_right_ae] with u hu hi
    have est := physical_fisher_row π₀ hD hm ep e1 hab.le hu.1 (hu.2.trans ht.2) sc.2.1.le q0 hi
    rw [eqE] at est
    exact est
  have iA : Integrable A T := iE.integral_prod_left
  have iC : Integrable C T := iB.integral_prod_left
  have iG : Integrable G T := iJ.integral_prod_left
  have sum := integral_mono_ae (((iA.const_mul ((1-η)^2)).div_const 2).sub (iC.div_const 8)) (iG.const_mul ((1-η)^2)) row
  change (∫ u,(1-η)^2*A u/2-C u/8 ∂T)≤∫ u,(1-η)^2*G u ∂T at sum
  rw [integral_sub ((iA.const_mul _).div_const 2) (iC.div_const 8),integral_div,integral_div,integral_const_mul,integral_const_mul] at sum
  change (1-η)^2*(∫ y,E₂ y ∂μ)/2-_/8≤(1-η)^2*(∫ y,J y ∂μ)
  have aEq : (∫ u,A u ∂T)=∫ p,E₂ p ∂μ := (integral_prod E₂ iE).symm
  have cEq : (∫ u,C u ∂T)=∫ p,B p ∂μ := (integral_prod B iB).symm
  have gEq : (∫ u,G u ∂T)=∫ p,J p ∂μ := (integral_prod J iJ).symm
  rw [aEq,cEq,gEq] at sum
  linarith only [sum,budget]

theorem physical_occupation_tail :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let Z := fun r p => forcingExtension hab.le (reverseSolutionPath π₀ hD hm ep.le hab.le p) r
    P.real {p | 2560000000000*(sqrt ((b-a)*(q+(b-a))*d)+(b-a)*sqrt q+q^2)≤
      ∫ r in a..b,sqrt (covarianceEnergy π₀ r (Z r p))}≤exp (-q) :=
  rebuilt_occupation_of_identities π₀ hD hm ep.le e1 hab hδ endTime hd hq
    (extended_channel_marginal π₀ hD hm ep hab.le) (physical_prefix_identities π₀ hD hm ep e1 hab hδ endTime hd hq)

end SqrtDiffusion.November.CorrectedDriver
