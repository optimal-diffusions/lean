import SqrtDiffusion.Posterior.WeightedInterpolationMeasure
import SqrtDiffusion.Posterior.AbsoluteTiltControl
import SqrtDiffusion.Posterior.TiltedHullControl.Interpolation
import SqrtDiffusion.Posterior.InterpolationLogDisk

/-! # Weighted Euler-tilted partitions on a fixed radial disk

The raw positive mixture has mass one, while its complex interpolation need
not. Weighted reverse KL is retained throughout; no sum over family size is
used to control the partition. Both interpolation and Euler coefficients are
multiplied by the same radial parameter.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators ENNReal
namespace SqrtDiffusion.Posterior

def weightedEulerCap : ℝ := 2001/6000
def weightedEulerRadius : ℝ := interpolationSectorRadius 1 weightedEulerCap
def weightedEulerPartitionConstant : ℝ := 2*interpolationRemainderConstant 3+4

theorem weightedEulerRadius_eq : weightedEulerRadius = 333/8000 := by
  norm_num [weightedEulerRadius, interpolationSectorRadius, weightedEulerCap]

theorem weightedEulerPartitionConstant_ge : 4 ≤ weightedEulerPartitionConstant := by
  have h : 0 ≤ interpolationRemainderConstant 3 := by
    unfold interpolationRemainderConstant; positivity
  unfold weightedEulerPartitionConstant
  linarith

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (ν : κ → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]

def weightedEulerKL (σ : κ → ℂ) : ℝ :=
  ∑ i, (σ i).re * (klDiv μ (ν i)).toReal

def weightedEulerCenter (σ : κ → ℂ) : ℂ :=
  ∑ i, σ i * ((klDiv μ (ν i)).toReal : ℂ)

def weightedEulerExponent (σ : κ → ℂ) (S : Ω → ℝ) (c : ℂ) (y : Ω) : ℂ :=
  interpolationExponent Finset.univ σ (fun i => llr (ν i) μ) y + c*(S y : ℂ)

def weightedEulerCenteredExponent (σ : κ → ℂ) (S : Ω → ℝ) (c : ℂ) (y : Ω) : ℂ :=
  weightedEulerExponent μ ν σ S c y + weightedEulerCenter μ ν σ

def weightedEulerRawPartition (σ : κ → ℂ) (S : Ω → ℝ) (c χ : ℂ) : ℂ :=
  ∫ y, Complex.exp (χ * weightedEulerExponent μ ν σ S c y) ∂μ

def weightedEulerCenteredPartition (σ : κ → ℂ) (S : Ω → ℝ) (c χ : ℂ) : ℂ :=
  ∫ y, Complex.exp (χ * weightedEulerCenteredExponent μ ν σ S c y) ∂μ

def weightedEulerLogPartition (σ : κ → ℂ) (S : Ω → ℝ) (c χ : ℂ) : ℂ :=
  Complex.log (weightedEulerRawPartition μ ν σ S c χ) + χ * weightedEulerCenter μ ν σ

/-- All premises concern original measures, moments and coefficients. -/
structure WeightedEulerHyp (σ : κ → ℂ) (S Θ : Ω → ℝ) (θ D : ℝ) : Prop where
  absolutelyContinuous : ∀ i, ν i ≪ μ
  finiteKL : ∀ i, klDiv μ (ν i) ≠ ∞
  re_nonneg : ∀ i, 0 ≤ (σ i).re
  sector : ∀ i, |(σ i).im| ≤ (σ i).re
  mass : ∑ i, (σ i).re ≤ weightedEulerCap
  measurable_S : Measurable S
  integrable_S : Integrable S μ
  centered_S : ∫ y, S y ∂μ = 0
  measurable_Θ : Measurable Θ
  nonneg_Θ : ∀ y, 0 ≤ Θ y
  bound_S : ∀ y, |S y| ≤ Θ y
  theta_pos : 0 < θ
  one_le_D : 1 ≤ D
  exp_integrable_base : Integrable (fun y => Real.exp (θ*Θ y)) μ
  exp_bound_base : (∫ y, Real.exp (θ*Θ y) ∂μ) ≤ Real.exp D
  exp_integrable_tested : ∀ i, Integrable (fun y => Real.exp (θ*Θ y)) (ν i)
  exp_bound_tested : ∀ i, (∫ y, Real.exp (θ*Θ y) ∂ν i) ≤ Real.exp D

variable {μ ν}

/-- Raw interpolation has absolute-mixture constant one without a unit complex mass premise. -/
theorem absoluteHullDomination_raw_interpolation
    (hν : ∀ i, ν i ≪ μ) (hf : ∀ i, klDiv μ (ν i) ≠ ∞)
    (σ : κ → ℂ) (hre : ∀ i, 0 ≤ (σ i).re) (hcap : ∑ i, (σ i).re ≤ 1) :
    AbsoluteHullDomination μ (interpolationMixtureIndex (Finset.univ : Finset κ))
      (interpolationMixtureDensity μ ν) (interpolationMixtureWeight Finset.univ σ) 1
      (interpolationWeight Finset.univ σ (fun i => llr (ν i) μ)) := by
  have hn (i : κ) : (∫ y, Real.exp (llr (ν i) μ y) ∂μ) = 1 :=
    integral_exp_reverse_llr_eq_one (klDiv_ne_top_iff.mp (hf i)).1 (hν i)
  refine
    { measurable := measurable_interpolationWeight _ _ _ (fun i _ => measurable_llr _ _)
      psi_measurable := ?_
      psi_nonneg := ?_
      psi_integral := ?_
      alpha_nonneg := ?_
      alpha_sum := (interpolationMixtureWeight_sum _ _).le
      one_le_C₁ := le_rfl
      dom_abs := ?_ }
  · intro k _; cases k with
    | none => exact measurable_const
    | some i => exact (measurable_llr _ _).exp
  · intro k _ y; cases k with
    | none => exact zero_le_one
    | some i => exact (Real.exp_pos _).le
  · intro k _; cases k with
    | none => simp [interpolationMixtureDensity]
    | some i => exact hn i
  · intro k hk; cases k with
    | none => change 0 ≤ 1-∑ i, (σ i).re; linarith
    | some i => exact hre i
  · exact Filter.Eventually.of_forall fun y => by
      rw [one_mul, interpolationMixtureDensity_sum]
      exact complex_exp_sum_norm_le _ σ (fun i => llr (ν i) μ y) (fun i _ => hre i) hcap

namespace WeightedEulerHyp
variable {σ : κ → ℂ} {S Θ : Ω → ℝ} {θ D : ℝ}
variable (h : WeightedEulerHyp μ ν σ S Θ θ D)
include h

omit [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)] in
theorem kl_nonneg : 0 ≤ weightedEulerKL μ ν σ :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (h.re_nonneg i) ENNReal.toReal_nonneg)

theorem norm_center_le : ‖weightedEulerCenter μ ν σ‖ ≤ 2*weightedEulerKL μ ν σ := by
  have hb := norm_sum_mul_logIntegralDeficit_le_weighted Finset.univ σ
    (fun i => llr (ν i) μ) (fun i _ => integrable_reverse_llr_of_klDiv_ne_top (h.finiteKL i))
    (fun i _ => integral_exp_reverse_llr_eq_one (klDiv_ne_top_iff.mp (h.finiteKL i)).1
      (h.absolutelyContinuous i)) 1 (fun i _ => h.re_nonneg i) (by simpa using h.sector)
  simpa only [weightedEulerCenter, weightedEulerKL, show (1:ℝ)+1=2 by norm_num,
    logIntegralDeficit_reverse_llr_eq_klDiv_toReal (h.finiteKL _)] using hb

theorem integrable_exponent (c : ℂ) : Integrable (weightedEulerExponent μ ν σ S c) μ :=
  (integrable_interpolationExponent _ _ _
    (fun i _ => integrable_reverse_llr_of_klDiv_ne_top (h.finiteKL i))).add
      (h.integrable_S.ofReal.const_mul c)

theorem integral_centeredExponent (c : ℂ) :
    Integrable (weightedEulerCenteredExponent μ ν σ S c) μ ∧
      (∫ y, weightedEulerCenteredExponent μ ν σ S c y ∂μ) = 0 := by
  refine ⟨(h.integrable_exponent c).add (integrable_const _), ?_⟩
  unfold weightedEulerCenteredExponent
  rw [integral_add (h.integrable_exponent c) (integrable_const _)]
  unfold weightedEulerExponent
  have hl : Integrable (interpolationExponent Finset.univ σ (fun i => llr (ν i) μ)) μ :=
    integrable_interpolationExponent _ _ _
      (fun i _ => integrable_reverse_llr_of_klDiv_ne_top (h.finiteKL i))
  rw [
    integral_add (f := fun y => interpolationExponent Finset.univ σ (fun i => llr (ν i) μ) y)
      (g := fun y => c*(S y : ℂ)) hl (h.integrable_S.ofReal.const_mul c),
    integral_const_mul, integral_complex_ofReal, h.centered_S]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  rw [integral_interpolationExponent _ _ _
    (fun i _ => integrable_reverse_llr_of_klDiv_ne_top (h.finiteKL i))]
  simp only [logIntegralDeficit_reverse_llr_eq_klDiv_toReal (h.finiteKL _)]
  unfold weightedEulerCenter
  ring

omit [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)] in
theorem disk_coefficients {χ : ℂ} (hχ : ‖χ-1‖ ≤ weightedEulerRadius) :
    ‖χ‖ ≤ 2 ∧ (∀ i, 0 ≤ (χ*σ i).re) ∧
      (∀ i, |(χ*σ i).im| ≤ 3*(χ*σ i).re) ∧
      2*∑ i, (χ*σ i).re ≤ 1 ∧
      weightedEulerKL μ ν (fun i => χ*σ i) ≤ 2*weightedEulerKL μ ν σ := by
  have hr : 0 < weightedEulerRadius := by rw [weightedEulerRadius_eq]; norm_num
  have hθ : ‖χ-1‖ ≤ interpolationSectorRadius 1 weightedEulerCap := hχ
  have hre := fun i => re_mul_nonneg_of_sector_disk (by norm_num : (0:ℝ)≤1)
    (by norm_num [weightedEulerCap] : 0≤weightedEulerCap) (h.re_nonneg i)
    (by simpa using h.sector i) hθ
  have hm := sum_re_mul_le_enlarged_cap Finset.univ (σ := σ)
    (by norm_num : (0:ℝ)≤1) (by norm_num [weightedEulerCap] : 0≤weightedEulerCap)
    (by norm_num [weightedEulerCap] : weightedEulerCap<1/2)
    (fun i _ => h.re_nonneg i) (by simpa using h.sector) h.mass hθ
  have hnorm := norm_le_one_add_sector_radius hθ
  refine ⟨hnorm.trans (by rw [← weightedEulerRadius, weightedEulerRadius_eq]; norm_num), hre,
    (fun i => by simpa only [show (2:ℝ)*1+1=3 by norm_num] using (im_mul_le_enlarged_sector (by norm_num : (0:ℝ)≤1)
      (by norm_num [weightedEulerCap] : 0≤weightedEulerCap) (h.re_nonneg i)
      (by simpa using h.sector i) hθ)), ?_, ?_⟩
  · rw [show interpolationSectorCap weightedEulerCap = 5001/12000 by
      norm_num [interpolationSectorCap, weightedEulerCap]] at hm
    linarith
  · unfold weightedEulerKL
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := re_mul_le_sector_factor (h.re_nonneg i) (by simpa using h.sector i) hθ
    have hc : 1+interpolationSectorRadius 1 weightedEulerCap*(1+1) ≤ 2 := by
      rw [← weightedEulerRadius, weightedEulerRadius_eq]; norm_num
    have hh := hi.trans (mul_le_mul_of_nonneg_right hc (h.re_nonneg i))
    nlinarith [mul_le_mul_of_nonneg_right hh
      (ENNReal.toReal_nonneg (a := klDiv μ (ν i)))]

theorem tilted_moments (c χ : ℂ) :
    TiltedMoments μ (interpolationMixtureIndex (Finset.univ : Finset κ))
      (interpolationMixtureDensity μ ν) Θ (fun y => (χ*c)*(S y : ℂ)) ‖χ*c‖ θ D := by
  refine
    { Θ_measurable := h.measurable_Θ
      Θ_nonneg := h.nonneg_Θ
      g_measurable := measurable_const.mul h.measurable_S.complex_ofReal
      b_nonneg := norm_nonneg _
      g_bound := ?_
      θ_pos := h.theta_pos
      one_le_D := h.one_le_D
      exp_integrable := ?_
      exp_moment := ?_ }
  · intro y
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (h.bound_S y) (norm_nonneg (χ*c))
  · intro i hi; cases i with
    | none =>
      rw [positiveWeightMeasure_interpolationMixtureDensity_none]
      exact h.exp_integrable_base
    | some i =>
      rw [positiveWeightMeasure_interpolationMixtureDensity_some ν
        (klDiv_ne_top_iff.mp (h.finiteKL i)).1 (h.absolutelyContinuous i)]
      exact h.exp_integrable_tested i
  · intro i hi; cases i with
    | none =>
      rw [positiveWeightMeasure_interpolationMixtureDensity_none]
      exact h.exp_bound_base
    | some i =>
      rw [positiveWeightMeasure_interpolationMixtureDensity_some ν
        (klDiv_ne_top_iff.mp (h.finiteKL i)).1 (h.absolutelyContinuous i)]
      exact h.exp_bound_tested i

/-- The raw Euler-tilted exponential is genuinely integrable and close to one on the disk. -/
theorem raw_partition_control (c : ℂ)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+
      32*(‖c‖*D/θ) ≤ 1/16)
    {χ : ℂ} (hχ : ‖χ-1‖ ≤ weightedEulerRadius) :
    Integrable (fun y => Complex.exp (χ*weightedEulerExponent μ ν σ S c y)) μ ∧
      ‖weightedEulerRawPartition μ ν σ S c χ-1‖ ≤
        2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+32*(‖c‖*D/θ) := by
  obtain ⟨hχn,hre,hsec,hcap,hW⟩ := h.disk_coefficients hχ
  let τ := ‖c‖*D/θ
  have hτ : 0 ≤ τ := by dsimp [τ]; have := h.one_le_D; have := h.theta_pos; positivity
  have hC := weightedEulerPartitionConstant_ge
  have hW0 := h.kl_nonneg
  have hb0 : 16*‖c‖*D ≤ θ := by
    have he : 16*(‖c‖*D/θ) ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0≤weightedEulerPartitionConstant) hW0]
    have he' : (16*‖c‖*D)/θ ≤ 1 := by simpa only [mul_div_assoc, mul_assoc] using he
    exact (div_le_iff₀ h.theta_pos).mp he' |>.trans_eq (one_mul θ)
  have hb : 8*‖χ*c‖*D ≤ θ := by
    have hn : ‖χ*c‖ ≤ 2*‖c‖ := by rw [norm_mul]; gcongr
    nlinarith [mul_le_mul_of_nonneg_right hn (by linarith [h.one_le_D] : 0≤D)]
  let w := interpolationWeight Finset.univ (fun i => χ*σ i) (fun i => llr (ν i) μ)
  have hdom := absoluteHullDomination_raw_interpolation h.absolutelyContinuous h.finiteKL
    (fun i => χ*σ i) hre (by linarith)
  obtain ⟨hint, hbound⟩ := absolute_tilt_first_moment_le hdom (h.tilted_moments c χ) hb
  have hwi : Integrable w μ := by
    exact (memLp_interpolationWeight_two Finset.univ (fun i => χ*σ i) (fun i => llr (ν i) μ)
      (fun i _ => measurable_llr _ _)
      (fun i _ => integral_exp_reverse_llr_eq_one (klDiv_ne_top_iff.mp (h.finiteKL i)).1
        (h.absolutelyContinuous i)) (fun i _ => hre i) hcap).integrable (by norm_num)
  have hdi : Integrable (fun y => w y*(Complex.exp ((χ*c)*(S y : ℂ))-1)) μ := by
    refine hint.mono' ((hdom.measurable.mul
      ((measurable_const.mul h.measurable_S.complex_ofReal).cexp.sub measurable_const)).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun y => by
      simp only [w, norm_mul, mul_comm]
      exact le_rfl
  have he (y : Ω) : Complex.exp (χ*weightedEulerExponent μ ν σ S c y) =
      w y+w y*(Complex.exp ((χ*c)*(S y : ℂ))-1) := by
    rw [weightedEulerExponent, mul_add, Complex.exp_add]
    have hw := interpolationWeight_mul_coefficients Finset.univ σ (fun i => llr (ν i) μ) χ y
    change Complex.exp (χ*interpolationExponent Finset.univ σ (fun i => llr (ν i) μ) y)*_ = _
    rw [← hw]
    rw [show χ*(c*(S y : ℂ))=(χ*c)*(S y : ℂ) by ring]
    ring
  have hfull : Integrable (fun y => Complex.exp (χ*weightedEulerExponent μ ν σ S c y)) μ :=
    (hwi.add hdi).congr (Filter.Eventually.of_forall fun y => (he y).symm)
  refine ⟨hfull, ?_⟩
  have hbase := norm_partition_interpolationWeight_sub_one_le_weighted_kl Finset.univ ν
    (fun i _ => h.absolutelyContinuous i) (fun i _ => h.finiteKL i) (fun i => χ*σ i) 3
    (by norm_num) (fun i _ => hre i) (fun i _ => hsec i) hcap
  have hbase' : ‖(∫ y, w y ∂μ)-1‖ ≤
      2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ := by
    have hc : 2*interpolationRemainderConstant 3+1+3=weightedEulerPartitionConstant := by
      unfold weightedEulerPartitionConstant; ring
    rw [hc] at hbase
    change ‖partition μ w-1‖ ≤ weightedEulerPartitionConstant*
      weightedEulerKL μ ν (fun i => χ*σ i) at hbase
    have hc0 : 0 ≤ weightedEulerPartitionConstant := by linarith
    have hb := hbase.trans (mul_le_mul_of_nonneg_left hW hc0)
    simpa only [partition, mul_assoc, mul_left_comm, mul_comm] using hb
  have hd : ‖∫ y, w y*(Complex.exp ((χ*c)*(S y : ℂ))-1) ∂μ‖ ≤ 32*(‖c‖*D/θ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [norm_mul, mul_comm ‖w _‖]
    have hn : ‖χ*c‖ ≤ 2*‖c‖ := by rw [norm_mul]; gcongr
    have hfrac := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hn (by linarith [h.one_le_D] : 0≤D)) h.theta_pos.le
    have hb := mul_le_mul_of_nonneg_left hfrac (by norm_num : (0:ℝ)≤16)
    have hbb : (∫ y, ‖Complex.exp ((χ*c)*(S y : ℂ))-1‖ * ‖w y‖ ∂μ) ≤
        16*((2*‖c‖)*D/θ) := by
      have hh : (∫ y, ‖Complex.exp ((χ*c)*(S y : ℂ))-1‖ * ‖w y‖ ∂μ) ≤
          16*(‖χ*c‖*D/θ) := by simpa only [one_mul, w] using hbound
      exact hh.trans hb
    exact hbb.trans_eq (by ring)
  unfold weightedEulerRawPartition
  simp_rw [he]
  rw [integral_add hwi hdi]
  have ht := norm_add_le ((∫ y, w y ∂μ)-1)
    (∫ y, w y*(Complex.exp ((χ*c)*(S y : ℂ))-1) ∂μ)
  calc
    _ = ‖((∫ y, w y ∂μ)-1)+
      (∫ y, w y*(Complex.exp ((χ*c)*(S y : ℂ))-1) ∂μ)‖ := by congr 1; ring
    _ ≤ _ := ht
    _ ≤ _ := add_le_add hbase' hd

omit [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)] h in
/-- Centering is a genuine integrable constant shift, not a complex log product rule. -/
theorem centered_partition_eq (c χ : ℂ)
    (hi : Integrable (fun y => Complex.exp (χ*weightedEulerExponent μ ν σ S c y)) μ) :
    Integrable (fun y => Complex.exp (χ*weightedEulerCenteredExponent μ ν σ S c y)) μ ∧
      weightedEulerCenteredPartition μ ν σ S c χ =
        Complex.exp (χ*weightedEulerCenter μ ν σ)*weightedEulerRawPartition μ ν σ S c χ := by
  have he (y : Ω) : Complex.exp (χ*weightedEulerCenteredExponent μ ν σ S c y) =
      Complex.exp (χ*weightedEulerCenter μ ν σ)*
        Complex.exp (χ*weightedEulerExponent μ ν σ S c y) := by
    rw [weightedEulerCenteredExponent, mul_add, Complex.exp_add, mul_comm]
  refine ⟨(hi.const_mul _).congr (Filter.Eventually.of_forall fun y => (he y).symm), ?_⟩
  unfold weightedEulerCenteredPartition weightedEulerRawPartition
  simp_rw [he]
  exact integral_const_mul _ _

/-- Both actual partitions are in the principal branch, and the log is genuinely centered. -/
theorem log_partition_control (c : ℂ)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+
      32*(‖c‖*D/θ) ≤ 1/16)
    {χ : ℂ} (hχ : ‖χ-1‖ ≤ weightedEulerRadius) :
    Integrable (fun y => Complex.exp (χ*weightedEulerCenteredExponent μ ν σ S c y)) μ ∧
      weightedEulerRawPartition μ ν σ S c χ ∈ Complex.slitPlane ∧
      weightedEulerCenteredPartition μ ν σ S c χ ∈ Complex.slitPlane ∧
      weightedEulerRawPartition μ ν σ S c χ ≠ 0 ∧
      weightedEulerCenteredPartition μ ν σ S c χ ≠ 0 ∧
      weightedEulerLogPartition μ ν σ S c χ =
        Complex.log (weightedEulerCenteredPartition μ ν σ S c χ) ∧
      ‖weightedEulerCenteredPartition μ ν σ S c χ-1‖ ≤
        4*(2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+32*(‖c‖*D/θ)) ∧
      ‖weightedEulerLogPartition μ ν σ S c χ‖ ≤
        (4*weightedEulerPartitionConstant+4)*weightedEulerKL μ ν σ+64*(‖c‖*D/θ) := by
  let δ := 2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+32*(‖c‖*D/θ)
  have hδ : δ ≤ 1/16 := hsmall
  have hW := h.kl_nonneg
  have hC := weightedEulerPartitionConstant_ge
  have hτ : 0 ≤ ‖c‖*D/θ := by have := h.theta_pos; have := h.one_le_D; positivity
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have h4W : 4*weightedEulerKL μ ν σ ≤ δ := by dsimp [δ]; nlinarith
  have hA : ‖χ*weightedEulerCenter μ ν σ‖ ≤ 4*weightedEulerKL μ ν σ := by
    rw [norm_mul]
    have hχn := (h.disk_coefficients hχ).1
    have hn := mul_le_mul hχn h.norm_center_le (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
    nlinarith
  have hAδ := hA.trans h4W
  have hA1 : ‖χ*weightedEulerCenter μ ν σ‖ ≤ 1 := by linarith
  obtain ⟨hi,hraw⟩ := h.raw_partition_control c hsmall hχ
  obtain ⟨hci,he⟩ := centered_partition_eq (μ := μ) (ν := ν) (σ := σ) (S := S) c χ hi
  have hrawhalf : ‖weightedEulerRawPartition μ ν σ S c χ-1‖ ≤ 1/2 := by linarith
  have hrslit := mem_slitPlane_of_norm_sub_one_le_half hrawhalf
  have hrne := ne_zero_of_norm_sub_one_le_half hrawhalf
  have hexp := Complex.norm_exp_sub_one_le hA1
  have hexpn : ‖Complex.exp (χ*weightedEulerCenter μ ν σ)‖ ≤ 2 := by
    have ht := norm_sub_norm_le (Complex.exp (χ*weightedEulerCenter μ ν σ)) (1:ℂ)
    rw [norm_one] at ht
    linarith
  have hcerror : ‖weightedEulerCenteredPartition μ ν σ S c χ-1‖ ≤ 4*δ := by
    rw [he]
    have hp := norm_mul_le (Complex.exp (χ*weightedEulerCenter μ ν σ))
      (weightedEulerRawPartition μ ν σ S c χ-1)
    have hb := mul_le_mul hexpn hraw (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
    have ht := norm_add_le
      (Complex.exp (χ*weightedEulerCenter μ ν σ)*(weightedEulerRawPartition μ ν σ S c χ-1))
      (Complex.exp (χ*weightedEulerCenter μ ν σ)-1)
    have heq : Complex.exp (χ*weightedEulerCenter μ ν σ)*weightedEulerRawPartition μ ν σ S c χ-1 =
        Complex.exp (χ*weightedEulerCenter μ ν σ)*(weightedEulerRawPartition μ ν σ S c χ-1)+
          (Complex.exp (χ*weightedEulerCenter μ ν σ)-1) := by ring
    rw [heq]
    exact ht.trans (by linarith)
  have hchalf : ‖weightedEulerCenteredPartition μ ν σ S c χ-1‖ ≤ 1/2 := by linarith
  have hcslit := mem_slitPlane_of_norm_sub_one_le_half hchalf
  have hcne := ne_zero_of_norm_sub_one_le_half hchalf
  have hlograw : ‖Complex.log (weightedEulerRawPartition μ ν σ S c χ)‖ ≤ 2*δ :=
    (norm_log_le_two_mul_norm_sub_one hrawhalf).trans (mul_le_mul_of_nonneg_left hraw (by norm_num))
  have hG : ‖weightedEulerLogPartition μ ν σ S c χ‖ ≤ 2*δ+4*weightedEulerKL μ ν σ :=
    (norm_add_le _ _).trans (add_le_add hlograw hA)
  have hGsmall : ‖weightedEulerLogPartition μ ν σ S c χ‖ ≤ 3/16 := by linarith
  have hGexp : Complex.exp (weightedEulerLogPartition μ ν σ S c χ) =
      weightedEulerCenteredPartition μ ν σ S c χ := by
    rw [weightedEulerLogPartition, Complex.exp_add, Complex.exp_log hrne, he, mul_comm]
  have hGim := Complex.abs_im_le_norm (weightedEulerLogPartition μ ν σ S c χ)
  have hlo : -Real.pi < (weightedEulerLogPartition μ ν σ S c χ).im := by
    have := neg_abs_le (weightedEulerLogPartition μ ν σ S c χ).im
    linarith [Real.two_le_pi]
  have hup : (weightedEulerLogPartition μ ν σ S c χ).im ≤ Real.pi := by
    have := le_abs_self (weightedEulerLogPartition μ ν σ S c χ).im
    linarith [Real.two_le_pi]
  have hidentity : weightedEulerLogPartition μ ν σ S c χ =
      Complex.log (weightedEulerCenteredPartition μ ν σ S c χ) := by
    rw [← hGexp, Complex.log_exp hlo hup]
  refine ⟨hci,hrslit,hcslit,hrne,hcne,hidentity,hcerror,?_⟩
  exact hG.trans_eq (by dsimp [δ]; ring)

end WeightedEulerHyp
end SqrtDiffusion.Posterior
