import SqrtDiffusion.November.PhysicalSpeedGradient
import SqrtDiffusion.November.ForwardGaussianEnergy
import SqrtDiffusion.Channel.CenteredMomentBounds
open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal NNReal InnerProductSpace Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem physical_speed_gradient_sq_le_noise (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (u : ℝ) (z : E) : ‖physicalSpeedGradient π₀ u z‖^2≤128*posteriorNoisePower π₀ 6 u z := by
  let G := physicalSpeedGradient π₀ u z
  let U := posteriorFluctuation π₀ u z
  let ν := posterior π₀ u z
  let B := occupationDirectionalObservable π₀ u z
  have i3 : Integrable (fun x ↦ ‖U x‖^3) ν := (memLp_posteriorFluctuation π₀ u z 3).integrable_norm_pow'
  have rep := (physical_speed_gradient_pair π₀ u z G).trans (occupation_speed_posterior_derivative π₀ h₂ u z G)
  change ⟪G,G⟫_ℝ=∫ x,⟪G,U x⟫_ℝ*B x ∂ν at rep
  rw [real_inner_self_eq_norm_sq] at rep
  have size : ‖G‖^2≤‖G‖*(∫ x,‖U x‖^3 ∂ν) := by
    rw [←integral_const_mul,rep]
    apply (le_abs_self _).trans
    rw [←Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (i3.const_mul ‖G‖)
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_mul]
    have b := occupation_observable_bounds π₀ u z x
    rw [Real.norm_of_nonneg b.1]
    exact (mul_le_mul (norm_inner_le_norm _ _) b.2 b.1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  have gbound : ‖G‖≤∫ x,‖U x‖^3 ∂ν := by
    by_cases hp : 0<‖G‖
    · rw [pow_two] at size
      exact (mul_le_mul_iff_right₀ hp).mp size
    · exact (le_of_not_gt hp).trans (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have m3 : MemLp (fun x ↦ ‖U x‖^3) 2 ν := by
    apply (memLp_two_iff_integrable_sq i3.aestronglyMeasurable).mpr
    simpa only [←pow_mul] using (memLp_posteriorFluctuation π₀ u z 6).integrable_norm_pow'
  have j := sq_integral_le_integral_sq _ m3
  simp only [←pow_mul] at j
  apply ((pow_le_pow_left₀ (norm_nonneg _) gbound 2).trans j).trans
  simpa only [U,ν,posteriorNoisePower,show 2^(6+1:ℕ)=(128:ℝ) by norm_num] using integral_fluctuation_moment_le_noise π₀ u z 6

theorem integrable_path_speed_gradient_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Measure ℝ) [IsFiniteMeasure T] (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (Z : ℝ → Ω → E) (mz : Measurable (Function.uncurry Z)) (law : ∀ᵐ u ∂T, P.map (Z u)=outputLaw π₀ u) :
    Integrable (fun p : ℝ × Ω ↦ ‖physicalSpeedGradient π₀ p.1 (Z p.1 p.2)‖^2) (T.prod P) := by
  apply ((integrable_path_noisePower P T π₀ Z mz law 6).const_mul 128).mono'
    (((continuous_physicalSpeedGradient π₀ h₂).measurable.comp (measurable_fst.prodMk mz)).norm.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun p ↦ (Real.norm_of_nonneg (sq_nonneg _)).le.trans (physical_speed_gradient_sq_le_noise π₀ h₂ _ _)

end SqrtDiffusion.November