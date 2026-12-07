import SqrtDiffusion.Posterior.ChannelShiftPackage
import Mathlib.MeasureTheory.Function.L2Space

/-! # Actual chi-square divergence of a spatial Gaussian-posterior shift

The squared likelihood ratio is integrable by the genuine exponential moment.
The normalizer identity and the numerical bound concern the actual RN derivative.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def posteriorSpatialChiSq (u : ℝ) (x Δ : (EuclideanSpace ℝ ι)) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((((Channel.posterior prior u (x + Δ)).rnDeriv
    (Channel.posterior prior u x) y).toReal - 1) ^ 2) ∂Channel.posterior prior u x

theorem posterior_spatial_rnDeriv_toReal (u : ℝ) (x Δ : (EuclideanSpace ℝ ι)) :
    (fun y => ((Channel.posterior prior u (x + Δ)).rnDeriv
      (Channel.posterior prior u x) y).toReal) =ᵐ[Channel.posterior prior u x]
    segmentTiltDensity (Channel.posterior prior u x) 1 Δ
      (Channel.posteriorFluctuation prior u x) := by
  rw [posterior_spatial_eq_tilted]
  have hm : Measurable (fun y => ⟪Δ, Channel.posteriorFluctuation prior u x y⟫) := by
    unfold Channel.posteriorFluctuation; fun_prop
  have h := MeasureTheory.rnDeriv_tilted_left_self (μ := Channel.posterior prior u x) hm.aemeasurable
  filter_upwards [h] with y hy
  rw [hy, ENNReal.toReal_ofReal (by positivity)]
  simp only [segmentTiltDensity, segmentTiltPartition, segmentTiltWeight, one_mul,
    div_eq_inv_mul]

theorem memLp_posterior_spatial_density (u c : ℝ) (hc : 0 < c) (x Δ : (EuclideanSpace ℝ ι))
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x)) :
    MemLp (segmentTiltDensity (Channel.posterior prior u x) 1 Δ
      (Channel.posteriorFluctuation prior u x)) 2 (Channel.posterior prior u x) := by
  have hU : Measurable (Channel.posteriorFluctuation prior u x) := by
    unfold Channel.posteriorFluctuation; fun_prop
  apply (memLp_two_iff_integrable_sq (by unfold segmentTiltDensity segmentTiltWeight; fun_prop)).2
  have h := (integrable_segmentTiltWeight 2 c hc Δ _ hU hexp).const_mul
    ((segmentTiltPartition (Channel.posterior prior u x) 1 Δ (Channel.posteriorFluctuation prior u x))⁻¹ ^ 2)
  apply h.congr
  filter_upwards [] with y
  unfold segmentTiltDensity segmentTiltWeight
  rw [mul_pow, ← Real.exp_nat_mul]
  simp

theorem integrable_posterior_spatial_density_sub_one_sq (u c : ℝ) (hc : 0 < c) (x Δ : (EuclideanSpace ℝ ι))
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x)) :
    Integrable (fun y => (segmentTiltDensity (Channel.posterior prior u x) 1 Δ
      (Channel.posteriorFluctuation prior u x) y - 1) ^ 2) (Channel.posterior prior u x) :=
  ((memLp_posterior_spatial_density prior u c hc x Δ hexp).sub (memLp_const 1)).integrable_sq

theorem posteriorSpatialChiSq_eq_ofReal_integral (u c : ℝ) (hc : 0 < c) (x Δ : (EuclideanSpace ℝ ι))
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x)) :
    posteriorSpatialChiSq prior u x Δ = ENNReal.ofReal
      (∫ y, (segmentTiltDensity (Channel.posterior prior u x) 1 Δ
        (Channel.posteriorFluctuation prior u x) y - 1) ^ 2 ∂Channel.posterior prior u x) := by
  unfold posteriorSpatialChiSq
  rw [lintegral_congr_ae (by
    filter_upwards [posterior_spatial_rnDeriv_toReal prior u x Δ] with y hy
    rw [hy])]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_posterior_spatial_density_sub_one_sq prior u c hc x Δ hexp)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm

theorem posteriorSpatialChiSq_ne_top (u c : ℝ) (hc : 0 < c) (x Δ : (EuclideanSpace ℝ ι))
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x)) : posteriorSpatialChiSq prior u x Δ ≠ ∞ := by
  rw [posteriorSpatialChiSq_eq_ofReal_integral prior u c hc x Δ hexp]
  exact ENNReal.ofReal_ne_top

theorem toReal_posteriorSpatialChiSq_eq_partition (u c : ℝ) (hc : 0 < c) (x Δ : (EuclideanSpace ℝ ι))
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x)) :
    (posteriorSpatialChiSq prior u x Δ).toReal =
      segmentTiltPartition (Channel.posterior prior u x) 2 Δ (Channel.posteriorFluctuation prior u x) /
        segmentTiltPartition (Channel.posterior prior u x) 1 Δ (Channel.posteriorFluctuation prior u x) ^ 2 - 1 := by
  let P := Channel.posterior prior u x
  let U := Channel.posteriorFluctuation prior u x
  let ρ := segmentTiltDensity P 1 Δ U
  have hU : Measurable U := by dsimp [U]; unfold Channel.posteriorFluctuation; fun_prop
  have hZ := segmentTiltPartition_ge_one 1 c hc Δ U hU hexp
    (Channel.integral_posteriorFluctuation prior u x)
  have hZne : segmentTiltPartition P 1 Δ U ≠ 0 := by linarith
  have hρ := memLp_posterior_spatial_density prior u c hc x Δ hexp
  have hρint : Integrable ρ P := hρ.integrable (by norm_num)
  have hρsq : Integrable (fun y => ρ y ^ 2) P := hρ.integrable_sq
  have hnorm : ∫ y, ρ y ∂P = 1 := by
    unfold ρ segmentTiltDensity
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZne
  have hsquare : ∫ y, ρ y ^ 2 ∂P = segmentTiltPartition P 2 Δ U / segmentTiltPartition P 1 Δ U ^ 2 := by
    have he (y : (EuclideanSpace ℝ ι)) : ρ y ^ 2 = (segmentTiltPartition P 1 Δ U)⁻¹ ^ 2 * segmentTiltWeight 2 Δ U y := by
      unfold ρ segmentTiltDensity segmentTiltWeight
      rw [mul_pow, ← Real.exp_nat_mul]
      simp
    simp_rw [he]
    rw [integral_const_mul]
    simp only [segmentTiltPartition, inv_pow, div_eq_inv_mul]
  have hres : ∫ y, (ρ y - 1)^2 ∂P = segmentTiltPartition P 2 Δ U / segmentTiltPartition P 1 Δ U ^ 2 - 1 := by
    have he (y : (EuclideanSpace ℝ ι)) : (ρ y - 1)^2 = (ρ y)^2 - 2*ρ y + 1 := by ring
    simp_rw [he]
    rw [integral_add (show Integrable (fun y => ρ y ^ 2 - 2*ρ y) P from hρsq.sub (hρint.const_mul 2)) (integrable_const 1),
      integral_sub hρsq (hρint.const_mul 2), integral_const_mul, hnorm, hsquare]
    simp [P]
    ring
  rw [posteriorSpatialChiSq_eq_ofReal_integral prior u c hc x Δ hexp,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))]
  exact hres

theorem toReal_posteriorSpatialChiSq_eq_exp (u c : ℝ) (hc : 0 < c) (x Δ : (EuclideanSpace ℝ ι))
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x)) :
    (posteriorSpatialChiSq prior u x Δ).toReal = Real.exp
      (Real.log (segmentTiltPartition (Channel.posterior prior u x) 2 Δ (Channel.posteriorFluctuation prior u x)) -
        2 * Real.log (segmentTiltPartition (Channel.posterior prior u x) 1 Δ (Channel.posteriorFluctuation prior u x))) - 1 := by
  have hU : Measurable (Channel.posteriorFluctuation prior u x) := by unfold Channel.posteriorFluctuation; fun_prop
  have hZ (θ : ℝ) : 0 < segmentTiltPartition (Channel.posterior prior u x) θ Δ (Channel.posteriorFluctuation prior u x) :=
    lt_of_lt_of_le (by norm_num) (segmentTiltPartition_ge_one θ c hc Δ _ hU hexp
      (Channel.integral_posteriorFluctuation prior u x))
  rw [toReal_posteriorSpatialChiSq_eq_partition prior u c hc x Δ hexp, Real.exp_sub,
    Real.exp_log (hZ 2), show Real.exp (2 * Real.log (segmentTiltPartition (Channel.posterior prior u x) 1 Δ (Channel.posteriorFluctuation prior u x))) =
      segmentTiltPartition (Channel.posterior prior u x) 1 Δ (Channel.posteriorFluctuation prior u x) ^ 2 by
        rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (hZ 1)]]

theorem posteriorSpatialChiSq_toReal_le (u c K R L : ℝ) (hc : 0 < c)
    (hR : 0 ≤ R) (hL : 1 ≤ L) (x Δ : (EuclideanSpace ℝ ι))
    (hΔ : 2 * ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (4 * ‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L)
    (hsmall : 12 * L * ‖Δ‖ ^ 2 ≤ Real.log 2) :
    (posteriorSpatialChiSq prior u x Δ).toReal ≤ 24 * L * ‖Δ‖ ^ 2 := by
  let P := Channel.posterior prior u x
  let U := Channel.posteriorFluctuation prior u x
  have hU : Measurable U := by dsimp [U]; unfold Channel.posteriorFluctuation; fun_prop
  have hnorm : ‖(2:ℝ) • Δ‖ = 2 * ‖Δ‖ := by rw [norm_smul]; norm_num
  have hbound := log_posterior_spatial_partition_le prior u 1 c K R L hc
    (by constructor <;> norm_num) hR hL x ((2:ℝ) • Δ) (by simpa only [hnorm] using hΔ)
    (by convert htail using 1; rw [hnorm]; congr 2; ring) hexp hK hcov
  have he : segmentTiltPartition P 1 ((2:ℝ) • Δ) U = segmentTiltPartition P 2 Δ U := by
    unfold segmentTiltPartition segmentTiltWeight
    simp only [inner_smul_left, RCLike.conj_to_real, one_mul]
  rw [he, one_pow, hnorm] at hbound
  have hZ : 0 ≤ Real.log (segmentTiltPartition P 1 Δ U) :=
    Real.log_nonneg (segmentTiltPartition_ge_one 1 c hc Δ U hU hexp
      (Channel.integral_posteriorFluctuation prior u x))
  rw [toReal_posteriorSpatialChiSq_eq_exp prior u c hc x Δ hexp]
  let B := 12 * L * ‖Δ‖ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : |B| ≤ 1 := by
    rw [abs_of_nonneg hB]
    exact hsmall.trans (by have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); linarith)
  have hnum := Real.abs_exp_sub_one_le hB1
  have hmono : Real.exp (Real.log (segmentTiltPartition P 2 Δ U) -
      2 * Real.log (segmentTiltPartition P 1 Δ U)) ≤ Real.exp B := by
    apply Real.exp_le_exp.mpr
    dsimp [B]
    nlinarith only [hbound, hZ]
  have hlast : Real.exp B - 1 ≤ 2 * B := (le_abs_self _).trans (by simpa only [abs_of_nonneg hB] using hnum)
  change _ ≤ 24 * L * ‖Δ‖ ^ 2
  dsimp [B] at hlast
  linarith

theorem posteriorSpatialChiSq_le (u c K R L : ℝ) (hc : 0 < c)
    (hR : 0 ≤ R) (hL : 1 ≤ L) (x Δ : (EuclideanSpace ℝ ι))
    (hΔ : 2 * ‖Δ‖ * R ≤ Real.log 2)
    (htail : (4 / c) * Real.exp (4 * ‖Δ‖ ^ 2 / c + K - c * R ^ 2 / 2) ≤ 1)
    (hexp : Integrable (fun y => Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2))
      (Channel.posterior prior u x))
    (hK : ∫ y, Real.exp (c * ‖Channel.posteriorFluctuation prior u x y‖ ^ 2)
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ L)
    (hsmall : 12 * L * ‖Δ‖ ^ 2 ≤ Real.log 2) :
    posteriorSpatialChiSq prior u x Δ ≤ ENNReal.ofReal (24 * L * ‖Δ‖ ^ 2) := by
  rw [← ENNReal.ofReal_toReal (posteriorSpatialChiSq_ne_top prior u c hc x Δ hexp)]
  exact ENNReal.ofReal_le_ofReal (posteriorSpatialChiSq_toReal_le prior u c K R L hc hR hL x Δ
    hΔ htail hexp hK hcov hsmall)

end SqrtDiffusion.Posterior
