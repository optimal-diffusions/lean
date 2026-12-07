import SqrtDiffusion.November.OccupationPotentialGradient
import SqrtDiffusion.November.FrozenSteinTime

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem steinVector_sq_le_trace_fisher (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (u : ℝ) (z : E) :
    ‖posteriorSteinVector π₀ u z‖^2 ≤ operatorTrace (posteriorCovariance π₀ u z)*posteriorFisherInformation π₀ u z := by
  let A := posteriorSteinVector π₀ u z
  let C := posteriorCovariance π₀ u z
  let J := posteriorFisherInformation π₀ u z
  by_cases hp : 0 < ‖A‖^2
  · have cs := posterior_stein_directional_sq π₀ h₂ u z A
    change ⟪A,A⟫_ℝ^2 ≤ ⟪C A,A⟫_ℝ * J at cs
    rw [real_inner_self_eq_norm_sq] at cs
    have bound : ⟪C A,A⟫_ℝ ≤ operatorTrace C*‖A‖^2 := calc
      _ ≤ ‖C A‖*‖A‖ := real_inner_le_norm _ _
      _ ≤ (operatorTrace C*‖A‖)*‖A‖ := mul_le_mul_of_nonneg_right
        ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_posteriorCovariance_le_trace π₀ u z) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
    exact le_of_mul_le_mul_right (a := ‖A‖^2) (by
      nlinarith only [cs,mul_le_mul_of_nonneg_right bound (posteriorFisherInformation_nonneg π₀ u z)]) hp
  · exact (le_of_not_gt hp).trans (mul_nonneg (trace_posteriorCovariance_nonneg π₀ u z) (posteriorFisherInformation_nonneg π₀ u z))

def posteriorNoisePower (π₀ : Measure E) [IsProbabilityMeasure π₀] (n : ℕ) (u : ℝ) (z : E) : ℝ :=
  ∫ x, ‖z-exp u • x‖^n ∂posterior π₀ u z

theorem measurable_posteriorNoisePower (π₀ : Measure E) [IsProbabilityMeasure π₀] (n : ℕ) :
    Measurable (fun p : ℝ × E ↦ posteriorNoisePower π₀ n p.1 p.2) :=
  measurable_posterior_integral π₀ (f := fun p : (ℝ × E) × E ↦ ‖p.1.2-exp p.1.1 • p.2‖^n)
    ((measurable_fst.snd.sub (measurable_fst.fst.exp.smul measurable_snd)).norm.pow_const n)

theorem steinVector_sq_le_noise (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (h₂ : MemLp id 2 π₀) (u : ℝ) (z : E) :
    ‖posteriorSteinVector π₀ u z‖^2 ≤ posteriorNoisePower π₀ 4 u z+100*posteriorNoisePower π₀ 8 u z := by
  let J := posteriorFisherInformation π₀ u z
  let H := operatorTrace (posteriorCovariance π₀ u z)
  have m : MemLp (fun x ↦ ‖z-exp u • x‖^4) 2 (posterior π₀ u z) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [←pow_mul] using integrable_posterior_noise_pow π₀ u z 8
  have h := sq_integral_le_integral_sq _ m
  simp only [←pow_mul] at h
  have j := pow_le_pow_left₀ (posteriorFisherInformation_nonneg π₀ u z) (posteriorFisherInformation_le_noise_fourth π₀ u z) 2
  have tr := trace_posteriorCovariance_sq_le_noise_fourth π₀ u z
  change (posteriorNoisePower π₀ 4 u z)^2 ≤ posteriorNoisePower π₀ 8 u z at h
  change J^2 ≤ (10*posteriorNoisePower π₀ 4 u z)^2 at j
  change H^2 ≤ posteriorNoisePower π₀ 4 u z at tr
  apply (steinVector_sq_le_trace_fisher π₀ h₂ u z).trans
  change H*J ≤ _
  nlinarith only [sq_nonneg (H-J),sq_nonneg H,sq_nonneg J,h,j,tr]

/-- Transfers Gaussian residual moments to the time-trajectory law using only the
actual one-time evaluation laws. No independence of different times is used. -/
theorem integrable_path_noisePower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Measure ℝ) [IsFiniteMeasure T] (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (Z : ℝ → Ω → E) (mz : Measurable (Function.uncurry Z))
    (law : ∀ᵐ u ∂T, P.map (Z u) = outputLaw π₀ u) (n : ℕ) :
    Integrable (fun p : ℝ × Ω ↦ posteriorNoisePower π₀ n p.1 (Z p.1 p.2)) (T.prod P) := by
  let F := posteriorNoisePower π₀ n
  have m := (measurable_posteriorNoisePower π₀ n).comp (measurable_fst.prodMk mz)
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [law] with u hu
    have h := integrable_posterior_noise_moment π₀ u n
    rw [←hu] at h
    exact h.comp_measurable (mz.comp measurable_prodMk_left)
  · apply (integrable_const (∫ g : E, ‖g‖^n ∂stdGaussian E)).congr
    filter_upwards [law] with u hu
    have mz' : Measurable (Z u) := mz.comp measurable_prodMk_left
    have mf : Measurable (F u) := by
      change Measurable ((fun p : ℝ × E ↦ posteriorNoisePower π₀ n p.1 p.2) ∘ (fun z : E ↦ (u,z)))
      exact (measurable_posteriorNoisePower π₀ n).comp (measurable_const.prodMk measurable_id)
    change _ = ∫ ω, ‖F u (Z u ω)‖ ∂P
    rw [←integral_map (f := fun z ↦ ‖F u z‖) mz'.aemeasurable mf.norm.aestronglyMeasurable,hu]
    calc
      _ = ∫ z, F u z ∂outputLaw π₀ u := (integral_posterior_noise_moment π₀ u n).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun z ↦ (Real.norm_of_nonneg
        (integral_nonneg fun x ↦ pow_nonneg (norm_nonneg _) n)).symm)

theorem integrable_path_steinVector_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Measure ℝ) [IsFiniteMeasure T] (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (Z : ℝ → Ω → E) (mz : Measurable (Function.uncurry Z)) (law : ∀ᵐ u ∂T, P.map (Z u)=outputLaw π₀ u) :
    Integrable (fun p : ℝ × Ω ↦ ‖posteriorSteinVector π₀ p.1 (Z p.1 p.2)‖^2) (T.prod P) := by
  apply ((integrable_path_noisePower P T π₀ Z mz law 4).add ((integrable_path_noisePower P T π₀ Z mz law 8).const_mul 100)).mono'
    (((measurable_posteriorSteinVector π₀).comp (measurable_fst.prodMk mz)).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with p
  change ‖‖posteriorSteinVector π₀ p.1 (Z p.1 p.2)‖^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact steinVector_sq_le_noise π₀ h₂ _ _

end SqrtDiffusion.November
