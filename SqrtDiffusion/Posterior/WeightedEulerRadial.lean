import SqrtDiffusion.Posterior.WeightedEulerTiltPartition

/-! # Genuine radial differentiation and Cauchy bounds for the centered Euler tilt

Four actual integrable exponential vertices supply a local derivative
majorant. The statement keeps the weighted KL cost and scales the complete
centered exponent; it makes no actual channel-Jeffreys identification.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped BigOperators
namespace SqrtDiffusion.Posterior
variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ν : κ → Measure Ω} [∀ i, IsProbabilityMeasure (ν i)]
variable {σ : κ → ℂ} {S Θ : Ω → ℝ} {θ D : ℝ}

namespace WeightedEulerHyp
variable (h : WeightedEulerHyp μ ν σ S Θ θ D)
include h

omit [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)] in
theorem measurable_centeredExponent (c : ℂ) :
    Measurable (weightedEulerCenteredExponent μ ν σ S c) :=
  ((measurable_interpolationExponent Finset.univ σ (fun i => llr (ν i) μ)
    (fun _i _ => measurable_llr _ _)).add
      (measurable_const.mul h.measurable_S.complex_ofReal)).add_const _

/-- Genuine integrability of the differentiated centered weight and its actual derivative. -/
theorem hasDerivAt_centeredPartition (c : ℂ)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+
      32*(‖c‖*D/θ) ≤ 1/16)
    {χ : ℂ} (hχ : ‖χ-1‖ < 3*weightedEulerRadius/4) :
    Integrable (fun y => weightedEulerCenteredExponent μ ν σ S c y *
      Complex.exp (χ*weightedEulerCenteredExponent μ ν σ S c y)) μ ∧
      HasDerivAt (weightedEulerCenteredPartition μ ν σ S c)
        (∫ y, weightedEulerCenteredExponent μ ν σ S c y *
          Complex.exp (χ*weightedEulerCenteredExponent μ ν σ S c y) ∂μ) χ := by
  have hr : 0 < weightedEulerRadius := by rw [weightedEulerRadius_eq]; norm_num
  have hv (ε δ : Bool) : Integrable (fun y => Complex.exp
      (exponentialRectangleVertex χ (weightedEulerRadius/16) ε δ *
        weightedEulerCenteredExponent μ ν σ S c y)) μ := by
    have hadm := exponentialRectangleVertex_mem_open_sector_disk
      (K := 1) (σ₀ := weightedEulerCap) (by norm_num)
      (by norm_num [weightedEulerCap]) hχ ε δ
    exact (h.log_partition_control c hsmall hadm.le).1
  exact hasDerivAt_exponentialIntegral_of_rectangle (h.measurable_centeredExponent c)
    (by positivity : 0 < weightedEulerRadius/16) (by simp; positivity) hv

/-- The derivative of the genuine centered principal log is its actual normalized expectation. -/
theorem hasDerivAt_logPartition (c : ℂ)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+
      32*(‖c‖*D/θ) ≤ 1/16)
    {χ : ℂ} (hχ : ‖χ-1‖ < 3*weightedEulerRadius/4) :
    HasDerivAt (weightedEulerLogPartition μ ν σ S c)
      ((weightedEulerCenteredPartition μ ν σ S c χ)⁻¹ *
        (∫ y, weightedEulerCenteredExponent μ ν σ S c y *
          Complex.exp (χ*weightedEulerCenteredExponent μ ν σ S c y) ∂μ)) χ := by
  have hr : 0 < weightedEulerRadius := by rw [weightedEulerRadius_eq]; norm_num
  have hχr : ‖χ-1‖ ≤ weightedEulerRadius := by linarith
  obtain ⟨_,_,hslit,_,_,_,_,_⟩ := h.log_partition_control c hsmall hχr
  have hd := (h.hasDerivAt_centeredPartition c hsmall hχ).2
  have hlog := (Complex.hasDerivAt_log hslit).comp χ hd
  have hnb : Metric.ball (1:ℂ) (3*weightedEulerRadius/4) ∈ nhds χ :=
    Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball, dist_eq_norm] using hχ)
  have he : weightedEulerLogPartition μ ν σ S c =ᶠ[nhds χ]
      fun ζ => Complex.log (weightedEulerCenteredPartition μ ν σ S c ζ) := by
    filter_upwards [hnb] with ζ hζ
    have hζr : ‖ζ-1‖ ≤ weightedEulerRadius := by
      rw [Metric.mem_ball, dist_eq_norm] at hζ
      linarith
    exact (h.log_partition_control c hsmall hζr).2.2.2.2.2.1
  simpa only [Function.comp_def, Complex.deriv_log, mul_comm] using
    hlog.congr_of_eventuallyEq he

theorem differentiableOn_logPartition (c : ℂ)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+
      32*(‖c‖*D/θ) ≤ 1/16) :
    DifferentiableOn ℂ (weightedEulerLogPartition μ ν σ S c)
      (Metric.ball (1:ℂ) (3*weightedEulerRadius/4)) := by
  intro χ hχ
  exact (h.hasDerivAt_logPartition c hsmall
    (by simpa only [Metric.mem_ball,dist_eq_norm] using hχ)).differentiableAt.differentiableWithinAt

/-- Cauchy controls the actual radial derivative with no cardinality loss. -/
theorem logPartition_cauchy_bound (c : ℂ)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+
      32*(‖c‖*D/θ) ≤ 1/16) :
    HasDerivAt (weightedEulerLogPartition μ ν σ S c)
      ((weightedEulerCenteredPartition μ ν σ S c 1)⁻¹ *
        (∫ y, weightedEulerCenteredExponent μ ν σ S c y *
          Complex.exp (weightedEulerCenteredExponent μ ν σ S c y) ∂μ)) 1 ∧
      ‖deriv (weightedEulerLogPartition μ ν σ S c) 1‖ ≤
        (2/weightedEulerRadius)*((4*weightedEulerPartitionConstant+4)*
          weightedEulerKL μ ν σ+64*(‖c‖*D/θ)) := by
  have hr : 0 < weightedEulerRadius := by rw [weightedEulerRadius_eq]; norm_num
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using h.hasDerivAt_logPartition c hsmall
      (by simpa using (show (0:ℝ)<3*weightedEulerRadius/4 by positivity) :
        ‖(1:ℂ)-1‖<3*weightedEulerRadius/4)
  · have hd := h.differentiableOn_logPartition c hsmall
    have hdcl := hd.diffContOnCl_ball (c := (1:ℂ)) (R := weightedEulerRadius/2) (by
      intro χ hχ
      have hn : ‖χ-1‖ ≤ weightedEulerRadius/2 := by
        simpa only [Metric.mem_closedBall,dist_eq_norm] using hχ
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      linarith)
    have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (show 0<weightedEulerRadius/2 by positivity) hdcl (by
        intro χ hχ
        have hn : ‖χ-1‖=weightedEulerRadius/2 := by
          simpa only [Metric.mem_sphere,dist_eq_norm] using hχ
        exact (h.log_partition_control c hsmall (by rw [hn]; linarith)).2.2.2.2.2.2.2)
    exact hb.trans_eq (by ring)

/-- The derivative at one is a genuinely integrable normalized centered expectation. -/
theorem deriv_logPartition_one_eq_integral (c : ℂ)
    (hsmall : 2*weightedEulerPartitionConstant*weightedEulerKL μ ν σ+
      32*(‖c‖*D/θ) ≤ 1/16) :
    let H := normalizedDensity μ (fun y => Complex.exp (weightedEulerCenteredExponent μ ν σ S c y))
    Integrable (fun y => H y * weightedEulerCenteredExponent μ ν σ S c y) μ ∧
      deriv (weightedEulerLogPartition μ ν σ S c) 1 =
        ∫ y, H y * weightedEulerCenteredExponent μ ν σ S c y ∂μ := by
  intro H
  have hr : 0 < weightedEulerRadius := by rw [weightedEulerRadius_eq]; norm_num
  have hc : ‖(1:ℂ)-1‖<3*weightedEulerRadius/4 := by simp; positivity
  have hi := (h.hasDerivAt_centeredPartition c hsmall hc).1
  simp only [one_mul] at hi
  have he (y : Ω) : H y * weightedEulerCenteredExponent μ ν σ S c y =
      (weightedEulerCenteredExponent μ ν σ S c y *
        Complex.exp (weightedEulerCenteredExponent μ ν σ S c y))/
          weightedEulerCenteredPartition μ ν σ S c 1 := by
    dsimp [H, normalizedDensity, partition, weightedEulerCenteredPartition]
    simp only [one_mul]
    ring
  refine ⟨(hi.div_const _).congr (Filter.Eventually.of_forall fun y => (he y).symm), ?_⟩
  rw [(h.logPartition_cauchy_bound c hsmall).1.deriv]
  simp_rw [he]
  rw [integral_div]
  ring

end WeightedEulerHyp
end SqrtDiffusion.Posterior
