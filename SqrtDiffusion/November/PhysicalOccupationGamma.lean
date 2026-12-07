import SqrtDiffusion.November.PhysicalSpeedGradientMoments
open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 660000

def physicalOccupationGamma (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z : E) : ℝ :=
  ∫ x,(occupationDirectionalObservable π₀ u z x)^2 ∂posterior π₀ u z

theorem physical_gamma_moments (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀) :
    Measurable (fun p : ℝ × E ↦ physicalOccupationGamma π₀ p.1 p.2) ∧
    (∀ u z,0≤physicalOccupationGamma π₀ u z ∧ physicalOccupationGamma π₀ u z≤32*posteriorNoisePower π₀ 4 u z) ∧
    ∀ u z v, ⟪v,physicalSpeedGradient π₀ u z⟫_ℝ^2 ≤ ⟪v,posteriorCovariance π₀ u z v⟫_ℝ*physicalOccupationGamma π₀ u z := by
  have mU := measurable_posteriorFluctuation π₀
  have pf : Measurable (fun p : (ℝ × E) × E ↦ p.1) := measurable_fst
  have mC := ((continuous_posteriorCovariance_joint π₀ h₂).measurable.comp pf)
  have mF := ((occupation_continuous_F π₀ h₂).measurable.comp pf)
  have ev : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have mCU := ev.measurable.comp (mC.prodMk mU)
  have mB := ((mU.inner mCU).div mF).pow_const 2
  refine ⟨measurable_posterior_integral π₀ (f := fun p : (ℝ × E) × E ↦ (occupationDirectionalObservable π₀ p.1.1 p.1.2 p.2)^2) mB,?_,?_⟩
  · intro u z
    refine ⟨integral_nonneg (fun _ ↦ sq_nonneg _),?_⟩
    have bound (x : E) : (occupationDirectionalObservable π₀ u z x)^2≤‖posteriorFluctuation π₀ u z x‖^4 := by
      obtain ⟨p,h⟩ := occupation_observable_bounds π₀ u z x
      exact (pow_le_pow_left₀ p h 2).trans_eq (by ring)
    apply (integral_mono ((occupation_observable_L2 π₀ u z).integrable_sq) ((memLp_posteriorFluctuation π₀ u z 4).integrable_norm_pow') bound).trans
    simpa only [posteriorNoisePower,show (2:ℝ)^(4+1:ℕ)=32 by norm_num] using integral_fluctuation_moment_le_noise π₀ u z 4
  · intro u z v
    rw [←real_inner_comm v (physicalSpeedGradient π₀ u z),physical_speed_gradient_pair,←real_inner_comm v (posteriorCovariance π₀ u z v)]
    exact occupation_speed_cauchy_schwarz π₀ h₂ u z v

/-- A Gaussian numerator bound gives a continuous majorant on each path
without any continuity assumption on Γ or any higher prior moment. -/
theorem physical_gamma_path_integrable (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (Z : ℝ → E) (cz : Continuous Z) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ physicalOccupationGamma π₀ u (Z u)) volume a b := by
  have enc : ContDiff ℝ 1 (fun p : ℝ × E ↦ (exp p.1,p.2)) := by fun_prop
  have hn := (contDiffOn_integral_weighted_polynomial_joint_infty π₀
    (f := fun _ ↦ (1:ℝ)) continuous_const 1 (by norm_num) 0 (by intro x;simp)).continuousOn
  have cN : Continuous (fun p : ℝ × E ↦ normalizer π₀ p.1 p.2) := by
    simpa only [Function.comp_def,normalizer,quadraticNormalizer,smul_eq_mul,mul_one] using
      hn.comp_continuous enc.continuous (fun p ↦ exp_pos p.1)
  obtain ⟨D,hD,bd⟩ := polynomial_gaussian_bound (c := 1/2) (by norm_num) 4
  have bo (u : ℝ) (z : E) : posteriorNoisePower π₀ 4 u z≤D/normalizer π₀ u z := by
    apply (le_div_iff₀ (normalizer_pos π₀ u z)).mpr
    rw [mul_comm]
    have ident := weighted_integral_eq_normalizer_smul π₀ u z (fun x ↦ ‖z-exp u • x‖^4)
    change (∫ x,quadraticWeight (exp u) z x*‖z-exp u • x‖^4 ∂π₀)=normalizer π₀ u z*posteriorNoisePower π₀ 4 u z at ident
    rw [←ident]
    apply (le_abs_self _).trans
    rw [←Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (integrable_const D) _).trans (show (∫ _ : E,D ∂π₀)≤D by simp)
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (quadraticWeight_pos _ _ _).le (by positivity)),mul_comm]
    have h := bd ‖z-exp u • x‖ (norm_nonneg _)
    change ‖z-exp u • x‖^4*exp (-‖z-exp u • x‖^2/2)≤D
    rw [show -‖z-exp u • x‖^2/2=-(1/2)*‖z-exp u • x‖^2 by ring]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖z-exp u • x‖≤1+‖z-exp u • x‖) 4) (exp_pos _).le).trans h
  have c := cN.comp (continuous_id.prodMk cz)
  have cd : Continuous (fun u ↦ 32*(D/normalizer π₀ u (Z u))) := continuous_const.mul (continuous_const.div c (fun u ↦ (normalizer_pos _ _ _).ne'))
  have hh := physical_gamma_moments π₀ h₂
  apply intervalIntegrable_iff.mpr
  apply (cd.intervalIntegrable a b).def'.mono' (hh.1.comp (measurable_id.prodMk cz.measurable)).aestronglyMeasurable
  exact ae_of_all _ fun u ↦ (Real.norm_of_nonneg (hh.2.1 u (Z u)).1).le.trans ((hh.2.1 u (Z u)).2.trans
    (mul_le_mul_of_nonneg_left (bo u (Z u)) (by norm_num)))

theorem integrable_physical_gamma_on_paths {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Measure ℝ) [IsFiniteMeasure T] (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (Z : ℝ → Ω → E) (mz : Measurable Z.uncurry) (law : ∀ᵐ u ∂T, P.map (Z u)=outputLaw π₀ u) :
    Integrable (fun p : ℝ × Ω ↦ physicalOccupationGamma π₀ p.1 (Z p.1 p.2)) (T.prod P) := by
  have h := physical_gamma_moments π₀ h₂
  apply ((integrable_path_noisePower P T π₀ Z mz law 4).const_mul 32).mono' (h.1.comp (measurable_fst.prodMk mz)).aestronglyMeasurable
  exact ae_of_all _ fun p ↦ (Real.norm_of_nonneg (h.2.1 _ _).1).le.trans (h.2.1 _ _).2

end SqrtDiffusion.November