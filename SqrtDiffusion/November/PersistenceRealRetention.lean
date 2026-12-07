import SqrtDiffusion.November.PersistenceGuideReplicas
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Only the real log likelihood along the true flow is tested. An arbitrary
positive-time displacement satisfies the pointwise size input of the
posterior theorem by choosing its own V. No uniform displacement bound is needed. -/
theorem persistence_guide_of_real_retention (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η K V p ℓ L C : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (he : η∈Icc 0 1) (hH : H∈Icc 0 (1/2:ℝ)) (hp : 2≤p) {z : E} (p1 : z∈startP1 π₀ s K)
    (hK : 1≤K) (low : sqrt (covarianceEnergy π₀ s z)≤L) (prec : 8*p*((1-η)*H)≤1/32)
    (amp : ℓ/p∈Icc 0 (1/256:ℝ)) (tail : (128*K)^2*exp (ℓ+2-p)≤1)
    (vel : (8/3)*sqrt (12*(ℓ/p))*sqrt L≤V) (cov : exp (2*((1-η)*H))*((4/3)*(exp 1*L+1))≤C) :
    let Z := startFlow π₀ hD hm s H hH.1 z
    let d := fun v => Z v-z-(exp v-1) • posteriorMean π₀ s z
    (∀ v∈Icc 0 ((1-η)*H),startPicardPotential π₀ s p z (v:ℂ) (d v,0)≤ℓ) →
    PersistenceRealGuide π₀ hD hm s H η V C hH.1 z := by
  intro Z d ret v hv
  have hπ := memLp_prior_of_nn_moment π₀ hm
  have hwin : (1-η)*H≤H := mul_le_of_le_one_left hH.1 (sub_le_self _ he.1)
  have hvt : |v|≤1/2 := by rw [abs_of_nonneg hv.1];exact hv.2.trans (hwin.trans hH.2)
  have pr : 8*p*|v|≤1/32 := by rw [abs_of_nonneg hv.1]; exact (mul_le_mul_of_nonneg_left hv.2 (by linarith)).trans prec
  have Z0 : Z 0=z := by
    dsimp only [Z,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith only [hH.1]⟩)]
    exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)
  have sz : ‖d v‖≤(‖d v‖/|v|)*|v| := by
    by_cases pos : v=0
    · simp [pos,d,Z0]
    · rw [div_mul_cancel₀ _ (abs_ne_zero.mpr pos)]
  have eq : z+(exp v-1) • posteriorMean π₀ s z+d v=Z v := by dsimp only [d];abel
  have m := persistence_real_endpoint_velocity π₀ hπ p1 hp v (d v) hvt sz pr (ret v hv) amp low
  have k := persistence_real_endpoint_covariance π₀ hπ p1 hK hp v (d v) hvt sz pr (ret v hv) amp tail low
  simp only [eq] at m k
  have hL := (sqrt_nonneg _).trans low
  refine ⟨m.trans vel,k.trans (LE.le.trans ?_ cov)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [pow_two,←exp_add]
  exact exp_le_exp.mpr (by linarith only [hv.2])
end SqrtDiffusion.November
