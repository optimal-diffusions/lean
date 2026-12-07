import SqrtDiffusion.November.PersistenceGuideContinuation
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 800000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem continuous_startFlow_pair (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s H : ℝ) (hH : 0≤H) : Continuous (fun p : E×ℝ => startFlow π₀ hD hm s H hH p.1 p.2) := by
  let hab : s≤s+H := le_add_of_nonneg_right hH
  let P := fun z : E => reverseSolutionPath π₀ hD hm (eta:=0) le_rfl hab (z,0)
  have cp : Continuous P := (continuous_reverseSolutionPath π₀ hD hm (eta:=0) le_rfl hab).comp (continuous_id.prodMk continuous_const)
  let u := fun t : ℝ => projIcc s (s+H) hab (s+t)
  have ct : Continuous u := continuous_projIcc.comp (continuous_const.add continuous_id)
  change Continuous (fun p : E×ℝ => P p.1 (u p.2))
  fun_prop (disch := assumption)

theorem measurable_persistenceExcessSource_joint (π₀ : Measure E) [IsProbabilityMeasure π₀] (V cut : ℝ) :
    Measurable (fun q : ℝ×E => persistenceExcessSource π₀ q.1 V cut q.2) := by
  let F := fun (q : ℝ×E) (x : E) => ENNReal.ofReal ((1+V^2+‖posteriorFluctuation π₀ q.1 q.2 x‖^2)*
    max (persistenceFlowScore π₀ q.1 q.2 x-cut) 0)
  change Measurable (fun q => ∫⁻ x,F q x ∂posteriorKernel π₀ q)
  apply Measurable.lintegral_kernel_prod_right
  have mu := measurable_posteriorFluctuation π₀
  have mc : Measurable (fun p : (ℝ×E)×E => posteriorCovariance π₀ p.1.1 p.1.2) := (measurable_posteriorCovariance π₀).comp measurable_fst
  dsimp only [Function.uncurry,F,persistenceFlowScore]
  fun_prop (disch := assumption)

private def lowFlowRow (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s V C cut : ℝ) (Z : E→ℝ→E) (z : E) (u : ℝ) : ℝ≥0∞ :=
  {t | sqrt (covarianceEnergy π₀ (s+t) (Z z t))≤C}.indicator
    (fun t => persistenceExcessSource π₀ (s+t) V cut (Z z t)) u

private theorem row_meas (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (s V C cut : ℝ) (Z : E→ℝ→E) (mz : Measurable (Function.uncurry Z)) :
    Measurable (Function.uncurry (lowFlowRow π₀ s V C cut Z)) := by
  classical
  let pair := fun p : E×ℝ => (s+p.2,Z p.1 p.2)
  have mp : Measurable pair := (measurable_const.add measurable_snd).prodMk mz
  let S := {p : E×ℝ | sqrt (covarianceEnergy π₀ (s+p.2) (Z p.1 p.2))≤C}
  have mS : MeasurableSet S := measurableSet_le (Measurable.comp (g:=fun a : ℝ×E => sqrt (covarianceEnergy π₀ a.1 a.2)) (f:=pair) (occupation_continuous_F π₀ hπ).measurable mp) measurable_const
  let Q := fun p : E×ℝ => persistenceExcessSource π₀ (s+p.2) V cut (Z p.1 p.2)
  have mQ : Measurable Q := Measurable.comp (f:=pair) (g:=fun p : ℝ×E => persistenceExcessSource π₀ p.1 V cut p.2) (measurable_persistenceExcessSource_joint π₀ V cut) mp
  have eq : Function.uncurry (lowFlowRow π₀ s V C cut Z)=S.indicator Q := by
    funext p
    by_cases h : sqrt (covarianceEnergy π₀ (s+p.2) (Z p.1 p.2))≤C <;> simp [Function.uncurry,lowFlowRow,S,Q,h]
  rw [eq];exact mQ.indicator mS

theorem measurable_persistenceLowFlowCharge (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s H η V C cut : ℝ) (hH : 0≤H) : Measurable (persistenceLowFlowCharge π₀ hD hm s H η V C cut hH) :=
  (row_meas π₀ (memLp_prior_of_nn_moment π₀ hm) s V C cut (startFlow π₀ hD hm s H hH) (continuous_startFlow_pair π₀ hD hm s H hH).measurable).lintegral_prod_right'

/-- Uniform time averaging of both weighted snapshot estimates on the real
guide. The supplier is its transported start law, independently of any exit
probability or derivative-jet estimate. -/
theorem persistence_mean_low_flow_charge (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η δ K k cut V C : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hδ : 0<δ) (hK : 1≤K) (hk : 0<k) (hc : 0≤cut) (hC : 0≤C)
    (small : k*C≤1/2) (prec : k^2/2≤1/32) (q : Measure E) [IsProbabilityMeasure q] :
    let T := (1-η)*H
    let Z := startFlow π₀ hD hm s H hH
    s+T≤ -log δ/2 →
    (∀ u∈Ioc 0 T,q.map (fun z => Z z u)≤outputLaw π₀ (s+u)) →
    (∫⁻ z,persistenceLowFlowCharge π₀ hD hm s H η V C cut hH z ∂q) ≤ ENNReal.ofReal T*
      (ENNReal.ofReal ((2/k)*exp (-(k*cut/4)))*
        (ENNReal.ofReal (2*(1+V^2)^2+2*(128*K)^2)+(1+ENNReal.ofReal (exp (2*k^2*C^2+16*k^2*K))))+
        ENNReal.ofReal (((1+V^2)^2+40960)*exp (-(K/2)))*ENNReal.ofReal (exp (16*intrinsicDimension (Fintype.card ι) δ π₀.support))) := by
  intro T Z stop tr
  let F := lowFlowRow π₀ s V C cut Z
  let B := ENNReal.ofReal ((2/k)*exp (-(k*cut/4)))*
        (ENNReal.ofReal (2*(1+V^2)^2+2*(128*K)^2)+(1+ENNReal.ofReal (exp (2*k^2*C^2+16*k^2*K))))+
        ENNReal.ofReal (((1+V^2)^2+40960)*exp (-(K/2)))*ENNReal.ofReal (exp (16*intrinsicDimension (Fintype.card ι) δ π₀.support))
  have hπ := memLp_prior_of_nn_moment π₀ hm
  have mf := row_meas π₀ hπ s V C cut Z (continuous_startFlow_pair π₀ hD hm s H hH).measurable
  change (∫⁻ z,(∫⁻ u in Ioc 0 T,F z u) ∂q)≤ENNReal.ofReal T*B
  rw [lintegral_lintegral_swap mf.aemeasurable]
  calc
    _ ≤ ∫⁻ _ in Ioc 0 T,B := by
      apply setLIntegral_mono' measurableSet_Ioc;intro u hu
      let S := {z | sqrt (covarianceEnergy π₀ (s+u) (Z z u))≤C}
      let Q := fun z => persistenceExcessSource π₀ (s+u) V cut (Z z u)
      have mz := (continuous_startFlow_start π₀ hD hm s H hH u).measurable
      have ms : MeasurableSet S := measurableSet_le (((measurable_covarianceEnergy π₀ (s+u)).comp mz).sqrt) measurable_const
      have eq : (fun z => F z u)=S.indicator Q := by
        funext z;by_cases h : z∈S <;> simp_all [S,Q,F,lowFlowRow]
      change (∫⁻ z,F z u ∂q)≤B
      rw [eq,lintegral_indicator ms]
      exact persistence_stopped_snapshot π₀ hπ hδ (by linarith only [stop,hu.2]) hK hk hc hC small prec q _ mz (tr u hu) S (fun _ h => h)
    _ = _ := by rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm]
end SqrtDiffusion.November
