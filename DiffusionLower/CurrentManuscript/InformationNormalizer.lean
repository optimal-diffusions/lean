import SqrtDiffusion.Channel.PosteriorTime
import SqrtDiffusion.Diffusion.ChannelOutputSecondMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Genuine log-normalizer bounds from the original prior's second moment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 600000

theorem information_normalizer_log_bounds (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    0≤-log (normalizer μ u z) ∧
      -log (normalizer μ u z)≤(∫x,‖z-exp u • x‖^2 ∂μ)/2 := by
  have hY : MemLp (fun x : E => z-exp u • x) 2 μ :=
    (memLp_const z).sub (hμ.const_smul (exp u))
  have hI : Integrable (fun x : E => -‖z-exp u • x‖^2/2) μ :=
    hY.integrable_norm_pow'.neg.div_const 2
  have hE : Integrable (fun x : E => exp (-‖z-exp u • x‖^2/2)) μ :=
    integrable_quadraticWeight μ (exp u) z
  have hJ := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ fun x => mem_univ (-‖z-exp u • x‖^2/2)) hI hE
  change exp (∫x,-‖z-exp u • x‖^2/2 ∂μ)≤normalizer μ u z at hJ
  have hLog := (le_log_iff_exp_le (normalizer_pos μ u z)).2 hJ
  rw [integral_div,integral_neg] at hLog
  exact ⟨neg_nonneg.2 (log_nonpos (normalizer_pos μ u z).le (normalizer_le_one μ u z)),by linarith⟩

theorem information_normalizer_quadratic_bound (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    -log (normalizer μ u z)≤‖z‖^2+exp (2*u)*(∫x,‖x‖^2 ∂μ) := by
  have hY : MemLp (fun x : E => z-exp u • x) 2 μ :=
    (memLp_const z).sub (hμ.const_smul (exp u))
  have hX : Integrable (fun x : E => ‖x‖^2) μ := hμ.integrable_norm_pow'
  apply (information_normalizer_log_bounds μ hμ u z).2.trans
  calc
    _ = ∫x,‖z-exp u • x‖^2/2 ∂μ := (integral_div 2 _).symm
    _ ≤ ∫x,‖z‖^2+(exp u)^2*‖x‖^2 ∂μ := by
      apply integral_mono (hY.integrable_norm_pow'.div_const 2)
        ((integrable_const _).add (hX.const_mul _))
      intro x
      change ‖z-exp u • x‖^2/2≤‖z‖^2+(exp u)^2*‖x‖^2
      have hh := norm_sub_le z (exp u • x)
      rw [norm_smul,Real.norm_of_nonneg (exp_pos u).le] at hh
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hh 2
      nlinarith [sq_nonneg (‖z‖-exp u*‖x‖)]
    _ = _ := by
      rw [integral_add (f := fun _ : E => ‖z‖^2) (g := fun x : E => (exp u)^2*‖x‖^2)
        (integrable_const _) (hX.const_mul _),integral_const_mul]
      simp only [integral_const,probReal_univ,one_smul]
      rw [← exp_nat_mul]
      norm_num only [Nat.cast_ofNat]

theorem integrable_information_log_normalizer (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    Integrable (fun z => log (normalizer μ u z)) (outputLaw μ u) := by
  have hOut := SqrtDiffusion.Diffusion.memLp_channelOutput_two μ hμ u
  have hM : Measurable (fun z : E => log (normalizer μ u z)) :=
    ((measurable_normalizer μ).comp (measurable_const.prodMk measurable_id)).log
  have hOutSq : Integrable (fun z : E => ‖z‖^2) (outputLaw μ u) := hOut.integrable_norm_pow'
  have hNeg : Integrable (fun z => -log (normalizer μ u z)) (outputLaw μ u) := by
    apply (hOutSq.add (integrable_const (exp (2*u)*(∫x,‖x‖^2 ∂μ)))).mono'
      hM.neg.aestronglyMeasurable
    filter_upwards with z
    change ‖-log (normalizer μ u z)‖≤‖z‖^2+exp (2*u)*(∫x,‖x‖^2 ∂μ)
    rw [Real.norm_eq_abs,abs_of_nonneg (information_normalizer_log_bounds μ hμ u z).1]
    exact information_normalizer_quadratic_bound μ hμ u z
  have hh := hNeg.neg
  change Integrable (fun z => - -log (normalizer μ u z)) (outputLaw μ u) at hh
  simpa only [neg_neg] using hh

end DiffusionLower.CurrentManuscript
