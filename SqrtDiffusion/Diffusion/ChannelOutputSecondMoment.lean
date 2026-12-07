import SqrtDiffusion.Diffusion.TruncatedReverseField
import SqrtDiffusion.Channel.Averaging
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # The actual channel output has a derived second moment

This supplies the initial L2 input for a reverse construction started from
q_a, directly from the original prior second moment and Gaussian product.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem memLp_channelOutput_two (hprior : MemLp id 2 prior) (a : ℝ) :
    MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (Channel.outputLaw prior a) := by
  rw [Channel.outputLaw,Channel.scaledOutput]
  apply (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mpr
  exact ((hprior.comp_fst (stdGaussian (EuclideanSpace ℝ ι))).const_smul (Real.exp a)).add
    ((IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ ι))).comp_snd prior)

theorem integral_channelOutput_norm_sq_le {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D) (a : ℝ) :
    (∫ z,‖z‖^2 ∂Channel.outputLaw prior a)≤2*Real.exp (2*a)*D+2*Fintype.card ι := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have hp := memLp_prior_of_nn_moment prior hm
  have hX := (hp.comp_fst γ).const_smul (Real.exp a)
  have hG := (IsGaussian.memLp_two_id (μ := γ)).comp_snd prior
  have hX2 := hX.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have hG2 := hG.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  change Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => ‖Real.exp a • p.1‖^2) (prior.prod γ) at hX2
  change Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => ‖p.2‖^2) (prior.prod γ) at hG2
  rw [Channel.outputLaw,Channel.scaledOutput,integral_map (by fun_prop) (by fun_prop)]
  calc
    _ ≤ ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        2*‖Real.exp a • p.1‖^2+2*‖p.2‖^2 ∂prior.prod γ := by
      apply integral_mono ((hX.add hG).integrable_norm_pow (by norm_num)) ((hX2.const_mul 2).add (hG2.const_mul 2))
      intro p
      change ‖Real.exp a • p.1+p.2‖^2≤2*‖Real.exp a • p.1‖^2+2*‖p.2‖^2
      have hn := norm_add_le (Real.exp a • p.1) p.2
      have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖Real.exp a • p.1‖-‖p.2‖)]
    _ = 2*Real.exp (2*a)*(∫ z,‖z‖^2 ∂prior)+2*Fintype.card ι := by
      rw [integral_add (hX2.const_mul 2) (hG2.const_mul 2),integral_const_mul,integral_const_mul]
      have he : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => ‖Real.exp a • p.1‖^2) =
          (fun p => (Real.exp a)^2*‖p.1‖^2) := by
        funext p
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos a).le,mul_pow]
      rw [he,integral_const_mul]
      rw [integral_fun_fst (μ := prior) (ν := γ) (fun z : EuclideanSpace ℝ ι => ‖z‖^2),
        integral_fun_snd (μ := prior) (ν := γ) (fun z : EuclideanSpace ℝ ι => ‖z‖^2)]
      simp only [probReal_univ,one_smul,γ,Channel.integral_norm_sq_stdGaussian]
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      gcongr
      exact prior_norm_sq_integral_le prior hm hD

end SqrtDiffusion.Diffusion
