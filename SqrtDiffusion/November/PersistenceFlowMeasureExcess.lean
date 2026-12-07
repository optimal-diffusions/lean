import SqrtDiffusion.November.PersistenceFlowDensityExcess
import SqrtDiffusion.November.PersistenceExcessMoments
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Explicit positive excess measure for a prefix of the deterministic guide.
The terminal posterior and initial posterior refer to the same latent signal. -/
theorem persistence_real_posterior_measure_excess (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H v cut : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (hv : v∈Icc 0 H) (hc : 0≤cut) (z : E) :
    let Z := startFlow π₀ hD hm s H hH z
    let ρ := fun u x => exp (posteriorLogDensity π₀ (s+u) (Z u) x)
    let S := fun u x => persistenceFlowScore π₀ (s+u) (Z u) x
    let e := fun x => exp (cut*v)*(∫ u in 0..v,ρ u x*max (S u x-cut) 0)
    posterior π₀ (s+v) (Z v) ≤ ENNReal.ofReal (exp (cut*v)) • posterior π₀ s z+
      π₀.withDensity (fun x => ENNReal.ofReal (e x)) := by
  intro Z ρ S e
  let c := exp (cut*v)
  let f := fun x => ENNReal.ofReal (exp (posteriorLogDensity π₀ s z x))
  have mf : Measurable f := by dsimp only [f,posteriorLogDensity];fun_prop
  have z0 : Z 0=z := by
    dsimp only [Z,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
    exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)
  rw [posterior_eq_withDensity_exp_log π₀ (s+v),posterior_eq_withDensity_exp_log π₀ s]
  change _ ≤ ENNReal.ofReal c • π₀.withDensity f+_
  rw [←withDensity_smul' _ f ENNReal.ofReal_ne_top]
  have meas : Measurable (ENNReal.ofReal c • f) := measurable_const.smul mf
  rw [←withDensity_add_left meas]
  apply withDensity_mono
  apply ae_of_all;intro x
  have pos : 0≤e x := mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg hv.1 (fun u _ => mul_nonneg (exp_pos _).le (le_max_right _ _)))
  have h := persistence_real_flow_density_excess π₀ (s:=s) hD hm hH hv hc z x
  change ρ v x≤c*(ρ 0 x+_) at h
  have zero : ρ 0 x=exp (posteriorLogDensity π₀ s z x) := by simp [ρ,z0]
  rw [mul_add,zero] at h
  change ENNReal.ofReal (ρ v x)≤ENNReal.ofReal c*f x+ENNReal.ofReal (e x)
  dsimp only [f];rw [←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_add (mul_nonneg (exp_pos _).le (exp_pos _).le) pos]
  exact ENNReal.ofReal_le_ofReal h
end SqrtDiffusion.November
