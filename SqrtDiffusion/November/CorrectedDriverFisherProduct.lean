import SqrtDiffusion.November.CorrectedDriverFisherMark

set_option warningAsError true
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0≤η) (e1 : η≤1) (hab : a≤b)

open FisherSample

theorem fisher_independent_row (N : Measure C(unitInterval,EuclideanSpace ℝ ι)) [IsProbabilityMeasure N]
    {rate q : ℝ} (hr : 0≤rate) (hq : 0≤q) :
    let Q := outputLaw π₀ b
    let μ := N.prod Q
    let S := frozenWeightMass π₀ hD hm ep e1 hab
    let V := frozenPrefixCovector π₀ hD hm ep e1 hab
    let obs := fun p : C(I,E) × E => (p.2,S (p.2,p.1),V (p.2,p.1))
    let Y := energy π₀ b rate q ∘ obs
    let J := fisher π₀ b rate q ∘ obs
    let B := cost π₀ b η rate q ∘ obs
    Integrable B μ → (1-η)^2*(∫ p,Y p ∂μ)/2-(∫ p,B p ∂μ)/8≤(1-η)^2*(∫ p,J p ∂μ) := by
  intro Q μ S V obs Y J B iB
  let U := FisherSample.weight rate q ∘ obs
  let X := FisherSample.cross π₀ b η rate q ∘ obs
  let F := fun p : C(I,E) × E => U p*(posteriorFisherInformation π₀ b p.2-operatorTrace (posteriorCovariance π₀ b p.2))
  let H := fun p : C(I,E) × E => U p*operatorTrace (posteriorCovariance π₀ b p.2)
  have mo : Measurable obs := measurable_snd.prodMk
    (((frozenWeightMass_measurable π₀ hD hm ep e1 hab).comp measurable_swap).prodMk
      ((frozenPrefixCovector_measurable π₀ hD hm ep e1 hab).comp measurable_swap))
  have mW : Measurable U := ((measurable_const.mul mo.snd.fst).min measurable_const).exp
  have bd (p) : ‖U p‖≤exp (2*q) := (Real.norm_of_nonneg (exp_pos _).le).le.trans (exp_le_exp.mpr (min_le_right _ _))
  have mulU {f : E→ℝ} (i : Integrable f Q) : Integrable (fun p : C(I,E) × E => U p*f p.2) μ :=
    (i.comp_snd N).bdd_mul mW.aestronglyMeasurable (ae_of_all _ bd)
  have iY : Integrable Y μ := mulU (integrable_covarianceEnergy π₀ b)
  have iJ : Integrable J μ := mulU (integrable_posteriorFisherInformation π₀ b)
  have iH : Integrable H μ := mulU (integrable_trace_posteriorCovariance π₀ b)
  have iF : Integrable F μ := mulU ((integrable_posteriorFisherInformation π₀ b).sub (integrable_trace_posteriorCovariance π₀ b))
  have md := (marks_measurable π₀ (memLp_prior_of_nn_moment π₀ hm) b η rate q).2.2.2
  have mX : Measurable X := md.comp mo
  have bound (p) : ‖X p‖≤(1-η)^2*J p+B p/4 := cross_bound π₀ (memLp_prior_of_nn_moment π₀ hm) b η rate q (obs p)
  have right : Integrable (fun p => (1-η)^2*J p+B p/4) μ := (iJ.const_mul _).add (iB.div_const 4)
  have iX : Integrable X μ := right.mono' mX.aestronglyMeasurable (ae_of_all _ bound)
  have row : ∀ᵐ ξ ∂N,
      (∫ z,(1-η)^2*Y (ξ,z) ∂Q)=(∫ z,(1-η)^2*F (ξ,z) ∂Q)-(∫ z,X (ξ,z) ∂Q) := by
    filter_upwards [iX.prod_right_ae] with ξ hx
    have eq := frozen_fisher_slice π₀ hD hm ep e1 hab ξ hr hq hx
    simpa only [Y,F,U,Function.comp_apply,X,obs,S,V,Q,FisherSample.cross,FisherSample.slope,FisherSample.energy,FisherSample.weight,mul_assoc] using eq
  have integ := integral_congr_ae row
  rw [integral_sub (iF.const_mul ((1-η)^2)).integral_prod_left iX.integral_prod_left] at integ
  have collapse {f : C(I,E) × E→ℝ} (if' : Integrable f μ) :
      (∫ ξ,∫ z,(1-η)^2*f (ξ,z) ∂Q ∂N)=(1-η)^2*(∫ p,f p ∂μ) := by
    rw [←integral_prod (fun p => (1-η)^2*f p) (if'.const_mul _),integral_const_mul]
  rw [collapse iY,collapse iF,←integral_prod X iX] at integ
  have eqF : F=fun p => J p-H p := by funext p;exact mul_sub ..
  rw [eqF,integral_sub iJ iH] at integ
  have hH : 0≤∫ p,H p ∂μ := integral_nonneg fun p => mul_nonneg (exp_pos _).le (trace_posteriorCovariance_nonneg π₀ b p.2)
  apply scaled_weighted_stein_lower (η:=η) («E»:=∫ p,Y p ∂μ) (J:=∫ p,J p ∂μ) (H:=∫ p,H p ∂μ) (cross:=∫ p,X p ∂μ) (B:=∫ p,B p ∂μ) hH integ
  have cmp := integral_mono iX.neg right (fun p => (neg_le_abs (X p)).trans (bound p))
  change (∫ p,-X p ∂μ)≤∫ p,(1-η)^2*J p+B p/4 ∂μ at cmp
  rw [integral_neg,integral_add (iJ.const_mul _) (iB.div_const 4),integral_const_mul,integral_div] at cmp
  exact cmp

end SqrtDiffusion.November.CorrectedDriver
