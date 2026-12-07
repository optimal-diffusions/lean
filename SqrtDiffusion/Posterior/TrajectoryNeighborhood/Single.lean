import SqrtDiffusion.Posterior.TrajectoryNeighborhood.Control

/-!
# Trajectory neighbourhood at one time: partial core of `lem:trajectory-neighborhood`

This is only the one-time control for admissible hull coefficients. It is NOT the full lemma:
analyticity in `u`, the Jeffreys bound, real-time exponential moments and part (c) are not proved in this file.

For admissible coefficients `(σ, c)` (`HullCoefficients`) and small tilt, the likelihood
`H = hullLikelihood` satisfies the `L²` bound, the covariance bound `158 L`, the directional
mean-offset bound and the weighted exponential moment bound (the positive measure `|H| ν_{s,z}`).
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L θ D V δ : ℝ}

/-- The smallness of the Euler-offset tilt used throughout: `64 ‖c‖ (D' + log(16/θ')) ≤ θ'` with
`θ' = 2θ/5`, `D'` the common-centre bound. -/
def TiltSmall (L θ D V δ : ℝ) (c : ℂ) : Prop :=
  64 * ‖c‖ * (trajExpBound L θ D V δ + Real.log (16 / trajExpExponent θ)) ≤ trajExpExponent θ

/-- **Hull control for `H_u` at one time.**  Let the tested family satisfy `TrajectoryTested`, let
`(σ,c)` be admissible (`HullCoefficients`, `∑ σ_i` of norm `≤ 2001/6000`) and the tilt small
(`TiltSmall`).  Write `μ = ν_{s,z}`, `H = hullLikelihood prior s z u x σ c`,
`Θ = |U|² + |r_s·U|` (`channelExpMomentStatistic`), `U = Y_s - m_s`, `θ' = 2θ/5`, `D'` the
common-centre bound, `ε = ‖c‖ D'/θ'` and `Jkl = ∑ KL(ν_{s,z} ‖ ν_i)`.  Then:

1. `H - 1 ∈ L²(μ)` and `∫ |H-1|² ≤ 32 C(2) (∑ Re σ_i) Jkl + 3584 ε²`;
2. for `θ'' + ‖c‖ ≤ θ'`: `|H| e^{θ''Θ}` is `μ`-integrable with integral `≤ 4 e^{D'}`
   (the weighted exponential moment bound of part (b), complex times);
3. `‖Cov_H(U)‖_F ≤ 158 L`, also for `U + m` (so for `Y_s`);
4. for every real direction `v`: the modulus, real and imaginary parts of `∑ v_i E_μ[H U_i]`
   have square at most `(32 C(2) (∑ Re σ_i) Jkl + 3584 ε²) ∫ ⟨v,U⟩² dμ`
   (the direction-wise form of `(Re ζ)(Re ζ)ᵀ, (Im ζ)(Im ζ)ᵀ ⪯ M C_s`, `v_u⁻¹ ζ_u = E_s[(H-1)U]`). -/
theorem trajectory_hull_control (hT : TrajectoryTested prior s z u x L θ D V δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : TiltSmall L θ D V δ c) :
    let μ := Channel.posterior prior s z
    let H := hullLikelihood prior s z u x σ c
    let Jkl := ∑ i, (InformationTheory.klDiv μ (Channel.posterior prior (u i) (x i))).toReal
    let ε := ‖c‖ * trajExpBound L θ D V δ / trajExpExponent θ
    let M := 32 * interpolationRemainderConstant 2 * (∑ i, (σ i).re) * Jkl + 3584 * ε ^ 2
    (MemLp (fun y => H y - 1) 2 μ ∧ (∫ y, ‖H y - 1‖ ^ 2 ∂μ) ≤ M) ∧
    (∀ θ'' : ℝ, θ'' + ‖c‖ ≤ trajExpExponent θ →
      Integrable (fun y => ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y)) μ ∧
      (∫ y, ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y) ∂μ) ≤
        4 * Real.exp (trajExpBound L θ D V δ)) ∧
    (complexFrobeniusNorm (complexCenteredSecondMoment μ H
        (Channel.posteriorFluctuation prior s z)) ≤ 158 * L ∧
      ∀ m : EuclideanSpace ℝ ι, complexFrobeniusNorm (complexCenteredSecondMoment μ H
        (fun y => Channel.posteriorFluctuation prior s z y + m)) ≤ 158 * L) ∧
    (∀ v : EuclideanSpace ℝ ι,
      ‖∑ i, (v i : ℂ) * complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i‖ ^ 2 ≤
          M * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ ∧
        (∑ i, v i * (complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i).re) ^ 2 ≤
          M * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ ∧
        (∑ i, v i * (complexWeightedMean μ H (Channel.posteriorFluctuation prior s z) i).im) ^ 2 ≤
          M * ∫ y, ⟪v, Channel.posteriorFluctuation prior s z y⟫ ^ 2 ∂μ) := by
  intro μ H Jkl ε M
  have hreg := hT.interpolationRegime hσ
  have hθ' := hT.theta_exp_pos
  have hθ1 := hT.theta_exp_le_one
  have hD' := hT.one_le_expBound
  have hcom := hT.common_exp
  have hUm := measurable_posteriorFluctuation (prior := prior) s z
  have hUμ : MemLp (Channel.posteriorFluctuation prior s z) 2 μ :=
    memLp_posteriorFluctuation_posterior s z s z
  have hUν : ∀ i ∈ (Finset.univ : Finset κ),
      MemLp (Channel.posteriorFluctuation prior s z) 2 (Channel.posterior prior (u i) (x i)) :=
    fun i _ => memLp_posteriorFluctuation_posterior s z (u i) (x i)
  have hcenter : ∫ y, Channel.posteriorFluctuation prior s z y ∂μ = 0 :=
    Channel.integral_posteriorFluctuation prior s z
  have hcovμ : Real.sqrt (frobeniusSq (realCenteredSecondMoment μ
      (Channel.posteriorFluctuation prior s z))) ≤ L :=
    sqrt_frobeniusSq_realCenteredSecondMoment_fluctuation_le prior le_rfl z z hT.cov_start
  have hcovν : ∀ i ∈ (Finset.univ : Finset κ), Real.sqrt (frobeniusSq (realCenteredSecondMoment
      (Channel.posterior prior (u i) (x i)) (Channel.posteriorFluctuation prior s z))) ≤ L :=
    fun i _ => sqrt_frobeniusSq_realCenteredSecondMoment_fluctuation_le prior (hT.time_ge i) z
      (x i) (hT.cov_tested i)
  have hM4 := eulerOffsetTilt_hullControl (μ := μ) Finset.univ σ
    (fun i => Channel.posterior prior (u i) (x i)) hreg
    (Channel.posteriorFluctuation prior s z) hUm hUμ hUν hcenter hT.one_le_L hcovμ hcovν
    (z - Channel.posteriorMean prior s z) hθ' hθ1 hD'
    (hcom.1.1) (hcom.1.2) (fun i _ => (hcom.2 i).1) (fun i _ => (hcom.2 i).2) c hc
  -- the interpolation likelihood has mass one
  have hH0 := (posteriorInterpolation_actual_L2 (hT.interpolationHyp hσ)).1
  have hae := hullLikelihood_ae_eq prior s z u x σ c hH0
  obtain ⟨⟨hi1, hb1, hz1⟩, ⟨hL2, hL2b⟩, hexp, ⟨hcov, hcov'⟩, hmean⟩ := hM4
  have hnorm : ∀ᵐ y ∂μ, ‖normalizedDensity μ (fun y => normalizedDensity μ
        (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) y *
          Complex.exp (c * ((⟪z - Channel.posteriorMean prior s z,
            Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ))) y‖ = ‖H y‖ := by
    filter_upwards [hae] with y hy
    rw [hy]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact (hL2.ae_eq (by filter_upwards [hae] with y hy; rw [hy]))
  · rw [← integral_congr_ae (f := fun y => ‖normalizedDensity μ (fun y => normalizedDensity μ
        (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) y *
          Complex.exp (c * ((⟪z - Channel.posteriorMean prior s z,
            Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ))) y - 1‖ ^ 2)
        (by filter_upwards [hae] with y hy; rw [hy])]
    exact hL2b.trans (le_of_eq (by simp only [M, Jkl, ε]))
  · intro θ'' hθ''
    obtain ⟨hI, hB⟩ := hexp θ'' hθ''
    refine ⟨(hI.congr (by filter_upwards [hnorm] with y hy; rw [hy]; try rfl)), ?_⟩
    refine le_of_eq_of_le ?_ hB
    exact integral_congr_ae (by filter_upwards [hnorm] with y hy; rw [hy]; try rfl)
  · rw [← complexCenteredSecondMoment_congr_ae hae]; exact hcov
  · intro m
    rw [← complexCenteredSecondMoment_congr_ae hae]; exact hcov' m
  · intro v
    rw [← complexWeightedMean_congr_ae hae]
    obtain ⟨h1, h2, h3⟩ := hmean v
    exact ⟨h1.trans (le_of_eq (by simp only [M, Jkl, ε])),
      h2.trans (le_of_eq (by simp only [M, Jkl, ε])),
      h3.trans (le_of_eq (by simp only [M, Jkl, ε]))⟩

end SqrtDiffusion.Posterior
