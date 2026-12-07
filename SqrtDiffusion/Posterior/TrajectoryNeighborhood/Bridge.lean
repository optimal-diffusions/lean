import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Defs

/-!
# Trajectory neighbourhood: the likelihood `H_u` agrees with the interpolation-plus-tilt form

`hullLikelihood` (normalized exponential of the centred hull exponent `Φ_u`) coincides, almost
everywhere, with `H₀ e^g / E_s[H₀ e^g]` of `TiltedHullControl`, where `H₀` is T3's normalized
interpolation likelihood and `g = c ⟪r_s, U⟫`.  This transfers all conclusions of
`eulerOffsetTilt_hullControl` to `hullLikelihood`.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

/-- **`H_u` is `H₀ e^g` normalized.**  With `H₀ = normalizedDensity μ (interpolationWeight univ σ llr)`
(`∫ H₀ = 1` is a hypothesis, proved for the actual laws by `posteriorInterpolation_actual_L2`). -/
theorem hullLikelihood_ae_eq (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ)
    (hH0 : (∫ y, normalizedDensity (Channel.posterior prior s z)
      (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i))
        (Channel.posterior prior s z))) y ∂Channel.posterior prior s z) = 1) :
    normalizedDensity (Channel.posterior prior s z)
        (fun y => normalizedDensity (Channel.posterior prior s z)
          (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i))
            (Channel.posterior prior s z))) y *
          Complex.exp (c * ((⟪z - Channel.posteriorMean prior s z,
            Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ))) =ᵐ[Channel.posterior prior s z]
      hullLikelihood prior s z u x σ c := by
  set μ := Channel.posterior prior s z with hμ
  set A : EuclideanSpace ℝ ι → ℂ := fun y => Complex.exp
    (∑ i ∈ (Finset.univ : Finset κ), σ i * ((channelTestedExponent prior s z (u i) (x i) y : ℝ) : ℂ))
    with hA
  set r := z - Channel.posteriorMean prior s z with hr
  set U := Channel.posteriorFluctuation prior s z with hU
  have hae : normalizedDensity μ (interpolationWeight Finset.univ σ
      (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) =ᵐ[μ] normalizedDensity μ A :=
    normalizedDensity_interpolationWeight_posterior_ae prior Finset.univ σ u x s z
  have hPA : partition μ A ≠ 0 := by
    intro h0
    have h1 : (∫ y, normalizedDensity μ A y ∂μ) = 0 := by
      simp only [normalizedDensity, integral_div]
      rw [h0]; simp
    rw [integral_congr_ae hae, h1] at hH0
    exact zero_ne_one hH0
  -- constants
  set E0 : ℂ := ∑ i, σ i * ((∫ y', trajTestedExponent prior s z u x i y' ∂μ : ℝ) : ℂ) with hE0
  set k : ℂ := (partition μ A)⁻¹ * Complex.exp E0 with hk
  have hk0 : k ≠ 0 := mul_ne_zero (inv_ne_zero hPA) (Complex.exp_ne_zero _)
  have hw : (fun y => normalizedDensity μ (interpolationWeight Finset.univ σ
      (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) y *
        Complex.exp (c * ((⟪r, U y⟫ : ℝ) : ℂ))) =ᵐ[μ]
      fun y => k * Complex.exp (hullExponent (trajCoeff σ c) (trajStat prior s z u x) y) := by
    filter_upwards [hae] with y hy
    rw [hy]
    simp only [normalizedDensity, hk, hullExponent_traj]
    have h1 : A y = Complex.exp E0 * Complex.exp (∑ i, σ i * (((trajTestedExponent prior s z u x i y -
        ∫ y', trajTestedExponent prior s z u x i y' ∂μ : ℝ)) : ℂ)) := by
      rw [← Complex.exp_add, hA]
      simp only [hE0]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [trajTestedExponent, Complex.ofReal_sub]
      ring
    rw [h1, Complex.exp_add]
    ring
  calc _ =ᵐ[μ] normalizedDensity μ (fun y => k * Complex.exp
        (hullExponent (trajCoeff σ c) (trajStat prior s z u x) y)) :=
        normalizedDensity_congr_ae μ hw
    _ = normalizedDensity μ (fun y => Complex.exp
        (hullExponent (trajCoeff σ c) (trajStat prior s z u x) y)) :=
        normalizedDensity_const_mul μ hk0 _
    _ = _ := rfl

/-- **`H_u` is the actual complex tilt density.**  If the natural-parameter exponent of
`channelComplexTiltExponent` at `p` is the hull combination `∑ σ_i f_i + c ⟪r_s, U⟫` of the tested
exponents, then `hullLikelihood` (built from the centred exponents) is the normalized density
`channelComplexTiltDensity` at `p` (the constants `E_s f_i` cancel in the normalization). -/
theorem hullLikelihood_eq_channelComplexTiltDensity (s : ℝ) (z : EuclideanSpace ℝ ι)
    (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ) (p : EulerTiltParameter ι)
    (hrep : ∀ y, channelComplexTiltExponent prior s z p y =
      ∑ i, σ i * ((trajTestedExponent prior s z u x i y : ℝ) : ℂ) +
        c * ((⟪z - Channel.posteriorMean prior s z, Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ)) :
    hullLikelihood prior s z u x σ c = channelComplexTiltDensity prior s z p := by
  set μ := Channel.posterior prior s z with hμ
  set E0 : ℂ := ∑ i, σ i * ((∫ y', trajTestedExponent prior s z u x i y' ∂μ : ℝ) : ℂ) with hE0
  have hexp : ∀ y, Complex.exp (channelComplexTiltExponent prior s z p y) =
      Complex.exp E0 * Complex.exp (hullExponent (trajCoeff σ c) (trajStat prior s z u x) y) := by
    intro y
    rw [← Complex.exp_add, hrep y, hullExponent_traj]
    congr 1
    simp only [hE0, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  unfold hullLikelihood channelComplexTiltDensity
  simp only [hexp]
  exact (normalizedDensity_const_mul μ (Complex.exp_ne_zero E0) _).symm

end SqrtDiffusion.Posterior
