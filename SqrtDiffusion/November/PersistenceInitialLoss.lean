import SqrtDiffusion.November.HistoryHellinger
import SqrtDiffusion.November.PersistenceClippedAffinity
import SqrtDiffusion.November.PersistencePrefixClock

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Hellinger cost of the actual initial replacement, from the same second
moment as the reverse path. The smoothing variance convention is N(0,I). -/
theorem persistence_initial_channel_loss (π₀ : Measure E) [IsProbabilityMeasure π₀] {D a : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) :
    squaredHellinger (outputLaw π₀ a) (stdGaussian E)≤exp a^2*D/4 := by
  let γ := stdGaussian E
  let K : Kernel E E := ⟨fun x => physicalGaussianShift (exp a • x), by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have eq (x:E) : physicalGaussianShift (exp a • x) s = γ ((fun g:E => g+exp a • x) ⁻¹' s) :=
      Measure.map_apply (show Measurable (fun g:E => g+exp a • x) by fun_prop) hs
    simp only [eq]
    exact measurable_measure_prodMk_left (ν:=γ)
      (hs.preimage (show Measurable (fun z : E×E => z.2+exp a • z.1) by fun_prop))⟩
  let _ : IsMarkovKernel K := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (physicalGaussianShift _))⟩
  have endK : (π₀ ⊗ₘ K).map Prod.snd=outputLaw π₀ a := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs,Measure.compProd_apply (measurable_snd hs),outputLaw,scaledOutput,
      Measure.map_apply (by fun_prop) hs,Measure.prod_apply (hs.preimage (by fun_prop))]
    apply lintegral_congr
    intro x
    change ((stdGaussian E).map (fun g => g+exp a • x)) s=_
    rw [Measure.map_apply (show Measurable (fun g:E => g+exp a • x) by fun_prop) hs]
    congr 1;ext g;change g+exp a • x∈s ↔ exp a • x+g∈s;rw [add_comm]
  have zero : physicalGaussianShift (0:E)=γ := by simp [physicalGaussianShift,γ]
  have ref : (π₀ ⊗ₘ Kernel.const E γ).map Prod.snd=γ := by
    rw [Measure.compProd_const];exact Measure.snd_prod
  have h := squaredHellinger_map_le (π₀ ⊗ₘ K) (π₀ ⊗ₘ Kernel.const E γ) Prod.snd measurable_snd
  simp only [endK,ref,common_decision_round π₀ K (Kernel.const E γ)] at h
  have row (x : E) : squaredHellinger (K x) (Kernel.const E γ x)≤(exp a^2/4)*‖x‖^2 := by
    change squaredHellinger (physicalGaussianShift (exp a • x)) γ≤_
    simp only [←zero,physicalGaussianShift_hellinger,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos a)]
    nlinarith only [add_one_le_exp (-(exp a*‖x‖)^2/8)]
  have π₂ := memLp_prior_of_nn_moment π₀ hm
  have ii : Integrable (fun x : E => ‖x‖^2) π₀ := π₂.norm.integrable_sq
  have mass : (∫ x,‖x‖^2 ∂π₀)≤D := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) ii.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hD)
  have avg := integral_mono_of_nonneg (ae_of_all _ fun _ => squaredHellinger_nonneg _ _)
    (ii.const_mul (exp a^2/4)) (ae_of_all _ row)
  rw [integral_const_mul] at avg
  exact h.trans (avg.trans ((mul_le_mul_of_nonneg_left mass (by positivity : 0≤exp a^2/4)).trans_eq (by ring)))

end SqrtDiffusion.November
