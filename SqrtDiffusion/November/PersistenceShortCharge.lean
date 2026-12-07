import SqrtDiffusion.November.PersistenceShortPotential

open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The short-time transport charge for the actual complex potential.
It applies to any iterate satisfying the displacement bound. -/
theorem persistence_short_potential (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K p V : ℝ} (hK : 0≤K) (hp : 0≤p) {z : E} (good : z∈startP1 π₀ s K)
    (t : ℂ) (d : E×E) (ht : ‖t‖≤1/2) (hd : ‖d.1‖+‖d.2‖≤V*‖t‖)
    (prec : 8*p*‖t‖≤1/32) :
    exp (startPicardPotential π₀ s p z t d)≤exp ((8*p*‖t‖)*(64*K+V^2)) := by
  let ν := posterior π₀ s z
  let θ := posteriorTheta π₀ s z
  let C := operatorTrace (posteriorCovariance π₀ s z)
  let w := 8*p*‖t‖
  let f := fun x => let b := startPicardExponent π₀ s z t d x
                    exp (p*(b.re+|b.im|))
  have w0 : 0≤w := by dsimp [w];positivity
  have ct : C≤32*K := transport_start_trace π₀ good
  have pos : 0≤w*(64*K+V^2) := mul_nonneg w0 (by positivity)
  have mθ : Measurable θ := by
    convert (measurable_posteriorTheta_fixed π₀ s).comp (show Measurable (fun x : E => (z,x)) by fun_prop) using 1
    rfl
  have it : Integrable (fun x => exp (w*θ x)) ν := by
    apply (integrable_posterior_theta_exp π₀ s z).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right prec (add_nonneg (sq_nonneg _) (abs_nonneg _)))
  have bnd : (∫ x,f x ∂ν)≤exp (w*(64*K+V^2)) := by
    calc
      _ ≤ ∫ x,exp (w*(C+V^2))*exp (w*θ x) ∂ν := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) (it.const_mul _)
        filter_upwards with x
        rw [←exp_add]
        apply exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left (transport_complex_envelope π₀ s z x t d ht hd) hp
        dsimp only [w,C,θ]
        linarith only [h]
      _ = exp (w*(C+V^2))*(∫ x,exp (w*θ x) ∂ν) := integral_const_mul _ _
      _ ≤ exp (w*(C+V^2))*exp (32*w*K) :=
        mul_le_mul_of_nonneg_left (transport_start_theta_exp π₀ good ⟨w0,prec⟩) (exp_pos _).le
      _ ≤ _ := by rw [←exp_add,exp_le_exp];nlinarith only [mul_le_mul_of_nonneg_left ct w0]
  change exp (log (∫ x,f x ∂ν))≤_
  by_cases pf : 0<∫ x,f x ∂ν
  · rwa [exp_log pf]
  · rw [show (∫ x,f x ∂ν)=0 from le_antisymm (le_of_not_gt pf) (integral_nonneg fun _ => (exp_pos _).le)]
    simpa using one_le_exp pos
end SqrtDiffusion.November
