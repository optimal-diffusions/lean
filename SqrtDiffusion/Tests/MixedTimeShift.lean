import SqrtDiffusion.Posterior.ChannelShiftChiSquare
import SqrtDiffusion.Tests.VirtualCompleteness

/-! # Actual likelihood ratios and Jeffreys divergence under a computed spatial shift -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Gaussian posterior damping supplies fourth moments under every actual posterior. -/
theorem memLp_channelEulerTiltExponent_posterior_two (s τ t : ℝ)
    (z Δ w : EuclideanSpace ℝ ι) :
    MemLp (channelEulerTiltExponent prior s τ z Δ) 2 (Channel.posterior prior t w) := by
  let U := Channel.posteriorFluctuation prior s z
  have hU2 : MemLp U 2 (Channel.posterior prior t w) :=
    ((Channel.memLp_posterior_nat prior t w 2).const_smul (Real.exp s)).sub (memLp_const _)
  have hU4 : MemLp U 4 (Channel.posterior prior t w) :=
    ((Channel.memLp_posterior_nat prior t w 4).const_smul (Real.exp s)).sub (memLp_const _)
  have hm : Measurable U := by dsimp [U]; unfold Channel.posteriorFluctuation; fun_prop
  have hs : MemLp (fun y => ‖U y‖ ^ 2) 2 (Channel.posterior prior t w) := by
    apply (memLp_two_iff_integrable_sq (hm.norm.pow_const 2).aestronglyMeasurable).2
    simpa only [← pow_mul] using hU4.integrable_norm_pow'
  have h := (hU2.const_inner (𝕜 := ℝ) ((Real.exp τ - 1) • (z - Channel.posteriorMean prior s z) + Real.exp τ • Δ)).sub
    (hs.const_mul ((Real.exp τ ^ 2 - 1) / 2))
  convert h using 1
  ext y
  unfold channelEulerTiltExponent channelEulerExponent U
  simp only [Pi.sub_apply]
  ring

/-- Actual posterior-pair likelihood ratios are square-integrable even under a third posterior. -/
theorem memLp_llr_posterior_pair_two (s u t : ℝ) (z x w : EuclideanSpace ℝ ι) :
    MemLp (llr (Channel.posterior prior s z) (Channel.posterior prior u x)) 2
      (Channel.posterior prior t w) := by
  have he := (posterior_pair_absolutelyContinuous prior t s w z).ae_le
    (llr_posterior_pair prior s u z x)
  apply (memLp_congr_ae he).mpr
  exact (((memLp_channelEulerTiltExponent_posterior_two prior s (u-s) t z
    (channelPosteriorPairDisplacement prior s u z x) w).neg).add (memLp_const _))

end SqrtDiffusion.Posterior
namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem toReal_jeffreys_posterior_shift_identity (s u : ℝ) (z x Δ : EuclideanSpace ℝ ι) :
    (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior u (x+Δ))).toReal -
      (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal =
    ⟪Δ, Channel.posteriorMean prior u (x+Δ) - Real.exp (u-s) • Channel.posteriorMean prior s z⟫ +
      (∫ y, llr (Channel.posterior prior u x) (Channel.posterior prior s z) y
        ∂Channel.posterior prior u (x+Δ)) -
      (∫ y, llr (Channel.posterior prior u x) (Channel.posterior prior s z) y
        ∂Channel.posterior prior u x) := by
  let P0 := Channel.posterior prior s z
  let P := Channel.posterior prior u x
  let Q := Channel.posterior prior u (x+Δ)
  let f := fun y => ⟪Δ, Channel.posteriorFluctuation prior u x y⟫
  let ell := llr P P0
  let logZ := Real.log (∫ y, Real.exp (f y) ∂P)
  have hf (t : ℝ) (w : EuclideanSpace ℝ ι) : Integrable f (Channel.posterior prior t w) :=
    ((((Channel.memLp_posterior_nat prior t w 2).const_smul (Real.exp u)).sub
      (memLp_const _)).const_inner (𝕜 := ℝ) Δ).integrable (by norm_num)
  have hell (t : ℝ) (w : EuclideanSpace ℝ ι) : Integrable ell (Channel.posterior prior t w) :=
    (Posterior.memLp_llr_posterior_pair_two prior u s t x z w).integrable (by norm_num)
  have hfm : Measurable f := by dsimp [f]; unfold Channel.posteriorFluctuation; fun_prop
  have he : Integrable (fun y => Real.exp (f y)) P := by
    simpa [f, Posterior.channelEulerTiltExponent, Posterior.channelEulerExponent] using
      Posterior.integrable_exp_channelEulerTiltExponent prior u 0 x Δ
  have hchain : llr Q P0 =ᵐ[P] fun y => f y - logZ + ell y := by
    dsimp [Q]
    rw [Posterior.posterior_spatial_eq_tilted]
    exact llr_tilted_left (Posterior.posterior_pair_absolutelyContinuous prior u s x z) he hfm.aemeasurable
  have hchainQ := (Posterior.posterior_pair_absolutelyContinuous prior u u (x+Δ) x).ae_le hchain
  have hchain0 := (Posterior.posterior_pair_absolutelyContinuous prior s u z x).ae_le hchain
  have hJ (t : ℝ) (w : EuclideanSpace ℝ ι) : jeffreysDiv (Channel.posterior prior t w) P0 ≠ ∞ :=
    jeffreysDiv_ne_top_iff _ _ |>.mpr ⟨Posterior.klDiv_posterior_pair_ne_top prior t s w z,
      Posterior.klDiv_posterior_pair_ne_top prior s t z w⟩
  rw [jeffreysDiv_comm P0 Q, jeffreysDiv_comm P0 P,
    toReal_jeffreysDiv_eq_integral_llr_sub Q P0 (hJ u (x+Δ)),
    toReal_jeffreysDiv_eq_integral_llr_sub P P0 (hJ u x),
    integral_congr_ae hchainQ, integral_congr_ae hchain0]
  rw [integral_add (show Integrable (fun y => f y - logZ) Q from (hf u (x+Δ)).sub (integrable_const logZ)) (hell u (x+Δ)),
    integral_sub (hf u (x+Δ)) (integrable_const logZ),
    integral_add (show Integrable (fun y => f y - logZ) P0 from (hf s z).sub (integrable_const logZ)) (hell s z),
    integral_sub (hf s z) (integrable_const logZ)]
  have hfi (t : ℝ) (w : EuclideanSpace ℝ ι) : ∫ y, f y ∂Channel.posterior prior t w =
      ⟪Δ, Real.exp (u-t) • Channel.posteriorMean prior t w - Channel.posteriorMean prior u x⟫ := by
    have hiU : Integrable (Channel.posteriorFluctuation prior u x) (Channel.posterior prior t w) :=
      (((Channel.memLp_posterior_nat prior t w 2).const_smul (Real.exp u)).sub
        (memLp_const _)).integrable (by norm_num)
    dsimp [f]
    rw [integral_inner hiU Δ, Posterior.integral_posteriorFluctuation_other]
  change _ = _
  rw [hfi u (x+Δ), hfi s z]
  simp only [sub_self, Real.exp_zero, one_smul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [inner_sub_right, inner_sub_right, inner_sub_right]
  ring

theorem abs_integral_llr_posterior_shift_sub_le (s u c : ℝ) (hc : 0 < c)
    (z x Δ : EuclideanSpace ℝ ι)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x)) :
    |(∫ y, llr (Channel.posterior prior u x) (Channel.posterior prior s z) y
      ∂Channel.posterior prior u (x+Δ)) -
      (∫ y, llr (Channel.posterior prior u x) (Channel.posterior prior s z) y
      ∂Channel.posterior prior u x)| ≤
    Real.sqrt (Posterior.posteriorSpatialChiSq prior u x Δ).toReal *
      Real.sqrt (variance (llr (Channel.posterior prior u x) (Channel.posterior prior s z))
        (Channel.posterior prior u x)) := by
  let P := Channel.posterior prior u x
  let Q := Channel.posterior prior u (x+Δ)
  let ell := llr P (Channel.posterior prior s z)
  let ρ := Posterior.segmentTiltDensity P 1 Δ (Channel.posteriorFluctuation prior u x)
  let f := fun y => ρ y - 1
  let g := fun y => ell y - ∫ y, ell y ∂P
  have hρ := Posterior.memLp_posterior_spatial_density prior u c hc x Δ hexp
  have hell := Posterior.memLp_llr_posterior_pair_two prior u s u x z x
  have hf : MemLp f 2 P := hρ.sub (memLp_const 1)
  have hg : MemLp g 2 P := hell.sub (memLp_const _)
  have hρint : Integrable ρ P := hρ.integrable (by norm_num)
  have hfint : Integrable f P := hf.integrable (by norm_num)
  have hellint : Integrable ell P := hell.integrable (by norm_num)
  have hRN := Posterior.posterior_spatial_rnDeriv_toReal prior u x Δ
  have hAC := Posterior.posterior_pair_absolutelyContinuous prior u u (x+Δ) x
  have hnorm : ∫ y, ρ y ∂P = 1 := by
    rw [← integral_congr_ae hRN]
    simpa only [probReal_univ] using Measure.integral_toReal_rnDeriv hAC
  have hzero : ∫ y, f y ∂P = 0 := by
    dsimp [f]
    rw [integral_sub hρint (integrable_const 1), hnorm]
    simp [P]
  have hweighted : (∫ y, ρ y * ell y ∂P) = ∫ y, ell y ∂Q := by
    calc
      _ = ∫ y, (Q.rnDeriv P y).toReal • ell y ∂P := integral_congr_ae (by
        filter_upwards [hRN] with y hy
        change ρ y * ell y = ((Channel.posterior prior u (x+Δ)).rnDeriv (Channel.posterior prior u x) y).toReal * ell y
        rw [hy])
      _ = _ := integral_rnDeriv_smul hAC
  have hfl : Integrable (fun y => f y * ell y) P := hf.integrable_mul hell
  have hfg : (∫ y, f y * g y ∂P) = (∫ y, ell y ∂Q) - ∫ y, ell y ∂P := by
    have he (y : EuclideanSpace ℝ ι) : f y * g y = f y * ell y - (∫ y, ell y ∂P) * f y := by
      dsimp [g]; ring
    simp_rw [he]
    rw [integral_sub hfl (hfint.const_mul _), integral_const_mul, hzero, mul_zero, sub_zero]
    have he' (y : EuclideanSpace ℝ ι) : f y * ell y = ρ y * ell y - ell y := by dsimp [f]; ring
    simp_rw [he']
    rw [integral_sub (show Integrable (fun y => ρ y * ell y) P from hρ.integrable_mul hell) hellint, hweighted]
  have hχ : (∫ y, f y ^ 2 ∂P) = (Posterior.posteriorSpatialChiSq prior u x Δ).toReal := by
    rw [Posterior.posteriorSpatialChiSq_eq_ofReal_integral prior u c hc x Δ hexp,
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))]
  have hvar : ∫ y, g y ^ 2 ∂P = variance ell P := (variance_eq_integral hell.aemeasurable).symm
  have hcs := integral_mul_norm_le_Lp_mul_Lq (show (2:ℝ).HolderConjugate 2 by constructor <;> norm_num)
    (show MemLp f (ENNReal.ofReal 2) P from by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) P from by simpa using hg)
  have hcs' : (∫ y, |f y * g y| ∂P) ≤ Real.sqrt (∫ y, f y^2 ∂P) * Real.sqrt (∫ y, g y^2 ∂P) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, abs_mul] using hcs
  rw [← hfg]
  exact (abs_integral_le_integral_abs).trans (by rw [hχ, hvar] at hcs'; exact hcs')

end SqrtDiffusion.Tests
