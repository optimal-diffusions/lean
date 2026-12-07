import SqrtDiffusion.Diffusion.PosteriorGrowthRadius

/-! # A uniform Gaussian denominator bound from the derived half-mass ball -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The normalizer here excludes the common Gaussian density constant. -/
theorem normalizer_ge_growthRadius {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (U : ℝ) {u : ℝ} (hu : u ≤ U) (z : EuclideanSpace ℝ ι) :
    (1/2 : ℝ) * Real.exp (-((‖z‖+signalGrowthRadius U D)^2)/2) ≤
      Channel.normalizer prior u z := by
  let S : Set (EuclideanSpace ℝ ι) := {x | ‖x‖ ≤ priorGrowthRadius D}
  let c := Real.exp (-((‖z‖+signalGrowthRadius U D)^2)/2)
  have hS : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  have hball : 1/2 ≤ prior.real S := priorGrowthRadius_half_mass prior hm hD
  have hi := Channel.integrable_quadraticWeight prior (Real.exp u) z
  have hbound : ∀ x ∈ S, c ≤ Channel.quadraticWeight (Real.exp u) z x := by
    intro x hx
    have hn := (norm_sub_le z (Real.exp u • x)).trans
      (add_le_add le_rfl (norm_signal_le_growthRadius U hu hx))
    have hR := (signalGrowthRadius_pos U hD).le
    apply Real.exp_le_exp.mpr
    change -((‖z‖+signalGrowthRadius U D)^2)/2 ≤ -‖z-Real.exp u • x‖^2/2
    nlinarith [norm_nonneg (z-Real.exp u • x)]
  calc
    (1/2 : ℝ)*c ≤ prior.real S*c := mul_le_mul_of_nonneg_right hball (Real.exp_pos _).le
    _ = ∫ _ in S, c ∂prior := by simp [mul_comm]
    _ ≤ ∫ x in S, Channel.quadraticWeight (Real.exp u) z x ∂prior := by
      apply integral_mono_ae (integrable_const _) hi.restrict
      filter_upwards [ae_restrict_mem hS] with x hx
      exact hbound x hx
    _ ≤ ∫ x, Channel.quadraticWeight (Real.exp u) z x ∂prior :=
      integral_mono_measure prior.restrict_le_self
        (ae_of_all prior (fun x => (Channel.quadraticWeight_pos _ _ x).le)) hi
    _ = Channel.normalizer prior u z := rfl

/-- A slightly weaker denominator with the source split radius A=a+R+1. -/
theorem normalizer_ge_growthSplit {D : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (U : ℝ) {u : ℝ} (hu : u ≤ U) (z : EuclideanSpace ℝ ι) :
    (1/2 : ℝ) * Real.exp (-((‖z‖+signalGrowthRadius U D+1)^2)/2) ≤
      Channel.normalizer prior u z := by
  apply le_trans _ (normalizer_ge_growthRadius prior hD hm U hu z)
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  nlinarith [norm_nonneg z, (signalGrowthRadius_pos U hD).le]

end SqrtDiffusion.Diffusion
