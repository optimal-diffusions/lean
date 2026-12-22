import SqrtDiffusion.Predictor.NovemberStartingCapsBridge
import SqrtDiffusion.Tests.ExactTestHistoryMeasurability
import SqrtDiffusion.Channel.PosteriorThetaConditional
import SqrtDiffusion.Algorithm.NovemberGridExactScoreBound

/-! A rigorous fixed-marginal occupation tail for the actual Gaussian
channel, uniform in eta. This linear-in-intrinsic-dimension benchmark does
not give the appendix's square-root dimension rate (which needs dynamic
dissipation). We charge an integral over all times, not a grid maximum. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Posterior SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Channel.Occupation
variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

def F (π : Measure V) [IsProbabilityMeasure π] (t : ℝ) (z : V) : ℝ :=
  Real.sqrt (frobeniusSq (channelCovarianceMatrix π t z))

theorem measurable_F (π : Measure V) [IsProbabilityMeasure π] : Measurable (Function.uncurry (F π)) := by
  unfold F Function.uncurry frobeniusSq
  exact (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
    (Tests.measurable_historyChannelCovarianceEntry π Prod.fst Prod.snd measurable_fst measurable_snd i j).pow_const 2))).sqrt

theorem exp_F_le_posterior_theta (π : Measure V) [IsProbabilityMeasure π] (t : ℝ) (z : V) :
    ENNReal.ofReal (Real.exp (F π t z/32)) ≤ ENNReal.ofReal (posteriorThetaExponentialMoment π t z) := by
  let P := posterior π t z
  let S := posteriorFluctuation π t z
  have hU := (measurable_channelComplexTilt_signal π t z).norm.pow_const 2
  have hi : Integrable (fun y => ‖S y‖^2) P := (memLp_posteriorFluctuation π t z 2).integrable_norm_pow'
  have hF : F π t z ≤ ∫ y, ‖S y‖^2 ∂P :=
    (startingFrobenius_le_trace π t z).trans_eq (posteriorTrace_eq_centered_secondMoment π t z)
  have he := ofReal_exp_integral_le_lintegral_exp P (fun y => (1/32:ℝ)*‖S y‖^2) (hU.const_mul _) (hi.const_mul _)
  rw [integral_const_mul] at he
  calc
    ENNReal.ofReal (Real.exp (F π t z/32)) ≤ ENNReal.ofReal (Real.exp ((1/32:ℝ)*(∫ y,‖S y‖^2 ∂P))) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hF]))
    _ ≤ _ := he
    _ ≤ ∫⁻ y,ENNReal.ofReal (Real.exp ((1/32:ℝ)*posteriorTheta π t z y)) ∂P := by
      apply lintegral_mono; intro y
      apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
    _ = _ := (ofReal_integral_eq_lintegral_ofReal (integrable_posterior_theta_exp π t z)
      (.of_forall fun _ => (Real.exp_pos _).le)).symm

/-- No assumed psi or exponential moment: the fixed-time bound is supplied
by the true posterior and the manuscript's intrinsic dimension. -/
theorem lintegral_exp_F_le (π : Measure V) [IsProbabilityMeasure π] {δ t : ℝ}
    (hδ : 0 < δ) (ht : t ≤ -Real.log δ/2) :
    (∫⁻ z,ENNReal.ofReal (Real.exp (F π t z/32)) ∂outputLaw π t) ≤
    ENNReal.ofReal (Real.exp (16*intrinsicDimension (Fintype.card ι) δ π.support)) := by
  apply (lintegral_mono (exp_F_le_posterior_theta π t)).trans
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_posteriorThetaExponentialMoment π t)
    (.of_forall (posteriorThetaExponentialMoment_nonneg π t)), integral_posteriorThetaExponentialMoment]
  exact ENNReal.ofReal_le_ofReal (joint_theta_exp_le_intrinsic π hδ ht)

section Average
variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

/-- Jensen on time followed by Tonelli; measurability and nonnegativity
are enough. The additional AE-integrability conclusion rules out a spurious
tail obtained by totalizing a nonintegrable Bochner integral at zero. -/
theorem exp_clock_jensen (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure T) [IsProbabilityMeasure ν]
    (g : T → X → ℝ) (hg : Measurable (Function.uncurry g)) (hpos : ∀ t x,0 ≤ g t x)
    (K : ℝ) (hmom : ∀ᵐ t ∂ν, (∫⁻ x,ENNReal.ofReal (Real.exp (g t x)) ∂μ) ≤ ENNReal.ofReal (Real.exp K)) :
    (∀ᵐ x ∂μ, Integrable (fun t => g t x) ν) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (∫ t,g t x ∂ν)) ∂μ) ≤ ENNReal.ofReal (Real.exp K) := by
  let f := fun p : T × X => Real.exp (g p.1 p.2)
  have hf : Measurable f := hg.exp
  have hle : (∫⁻ p,ENNReal.ofReal (f p) ∂ν.prod μ) ≤ ENNReal.ofReal (Real.exp K) := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (f p)) (ENNReal.measurable_ofReal.comp hf).aemeasurable]
    exact (lintegral_mono_ae hmom).trans_eq (by simp)
  have hI : Integrable f (ν.prod μ) := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (Real.exp_pos _).le)).mpr
      (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hJ : Integrable (Function.uncurry g) (ν.prod μ) := by
    apply hI.mono' hg.aestronglyMeasurable
    refine .of_forall (fun p => ?_)
    change ‖g p.1 p.2‖ ≤ Real.exp (g p.1 p.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (hpos p.1 p.2)]
    exact (by linarith only [Real.add_one_le_exp (g p.1 p.2)] : g p.1 p.2 ≤ Real.exp (g p.1 p.2))
  have hsec : ∀ᵐ x ∂μ, Integrable (fun t => g t x) ν := hJ.prod_left_ae
  refine ⟨hsec, ?_⟩
  calc
    _ ≤ ∫⁻ x,∫⁻ t,ENNReal.ofReal (Real.exp (g t x)) ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hsec] with x hx
      exact ofReal_exp_integral_le_lintegral_exp ν _ (hg.comp measurable_prodMk_right) hx
    _ = ∫⁻ p,ENNReal.ofReal (f p) ∂ν.prod μ := by
      rw [lintegral_prod_symm (fun p => ENNReal.ofReal (f p)) (ENNReal.measurable_ofReal.comp hf).aemeasurable]
    _ ≤ _ := hle
end Average

end SqrtDiffusion.Channel.Occupation
