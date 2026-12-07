import SqrtDiffusion.November.PersistenceExcessContinuation
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
set_option maxHeartbeats 800000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- All real times on the guide prefix contribute only while the covariance
is below the stopping threshold. This avoids a measurable first-hitting-time
premise when averaging over starting observations. -/
def persistenceLowFlowCharge (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s H η V C cut : ℝ) (hH : 0≤H) (z : E) : ℝ≥0∞ :=
  let Z := startFlow π₀ hD hm s H hH z
  ∫⁻ u in Ioc 0 ((1-η)*H),({t | sqrt (covarianceEnergy π₀ (s+t) (Z t))≤C}).indicator
    (fun t => persistenceExcessSource π₀ (s+t) V cut (Z t)) u

theorem persistence_real_guide_of_low_charge (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η V C cut t b L : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (he : η∈Icc 0 1) (hc : 0≤cut) (hb : 0≤b) (ht : 0<t) (hV : 0<V) (lc : L<C)
    (z : E) (low : sqrt (covarianceEnergy π₀ s z)≤L) :
    let T := (1-η)*H
    let c := exp (cut*T)
    (∀ v∈Icc 0 T,exp v*((exp (cut*v)*L+2*b+(exp (cut*v)-1+2*b)*t^2)/(2*t))<V ∧ exp v^2*(exp (cut*v)*L+b)<C) →
    ENNReal.ofReal c*(2*persistenceLowFlowCharge π₀ hD hm s H η V C cut hH z)≤ENNReal.ofReal b →
    PersistenceRealGuide π₀ hD hm s H η V C hH z := by
  intro T c margins budget
  let Z := startFlow π₀ hD hm s H hH z
  let f := fun u => ‖posteriorMean π₀ (s+u) (Z u)-exp u • posteriorMean π₀ s z‖
  let g := fun u => sqrt (covarianceEnergy π₀ (s+u) (Z u))
  let Q := fun u => persistenceExcessSource π₀ (s+u) V cut (Z u)
  let J := persistenceLowFlowCharge π₀ hD hm s H η V C cut hH z
  have z0 : Z 0=z := by
    dsimp only [Z,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
    exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)
  have cz : Continuous Z := by
    let hab : s≤s+H := le_add_of_nonneg_right hH
    let path := reverseSolutionPath π₀ hD hm (eta:=0) le_rfl hab (z,0)
    exact (forcingExtension hab path).continuous.comp (continuous_const.add continuous_id)
  have pair : Continuous (fun u : ℝ => (s+u,Z u)) := (continuous_const.add continuous_id).prodMk cz
  have mf : Continuous f := (((contDiff_posteriorMean_joint π₀).continuous.comp pair).sub
    (continuous_exp.smul (continuous_const (y:=posteriorMean π₀ s z)))).norm
  have mF := occupation_continuous_F π₀ (memLp_prior_of_nn_moment π₀ hm)
  have mg : Continuous g := Continuous.comp (g:=fun p : ℝ×E => sqrt (covarianceEnergy π₀ p.1 p.2))
    (f:=fun u : ℝ => (s+u,Z u)) mF pair
  have f0 : f 0<V := by simpa only [f,add_zero,z0,exp_zero,one_smul,sub_self,norm_zero]
  have g0 : g 0<C := by simpa only [g,add_zero,z0] using low.trans_lt lc
  have tr : T≤H := by dsimp only [T];nlinarith only [mul_nonneg he.1 hH]
  have improve v (hv : v∈Icc 0 T) (keep : ∀ u∈Icc 0 v,f u≤V ∧ g u≤C) : f v<V ∧ g v<C := by
    have charge : (∫⁻ u in Ioc 0 v,Q u)≤J := by
      let good := {u | g u≤C}
      calc
        _ = ∫⁻ u in Ioc 0 v,good.indicator Q u := by
          apply setLIntegral_congr_fun measurableSet_Ioc;intro u hu
          exact (indicator_of_mem (show u∈good from (keep u ⟨hu.1.le,hu.2⟩).2) Q).symm
        _ ≤ _ := lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_right hv.2) le_rfl) le_rfl
    have ec : exp (cut*v)≤c := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hc)
    have goal := persistence_real_prefix_improvement π₀ hD hm hH (show v∈Icc 0 H from ⟨hv.1,hv.2.trans tr⟩) hc hb ht z low
      (fun u hu => (keep u ⟨hu.1.le,hu.2⟩).1) ((mul_le_mul' (ENNReal.ofReal_le_ofReal ec) (mul_le_mul_right charge 2)).trans budget)
    exact ⟨goal.1.trans_lt (margins v hv).1,goal.2.trans_lt (margins v hv).2⟩
  intro v hv
  obtain ⟨a,d⟩ := persistence_continue_two_real_bounds mf mg f0 g0 improve v hv
  exact ⟨a.le,d.le⟩
end SqrtDiffusion.November
