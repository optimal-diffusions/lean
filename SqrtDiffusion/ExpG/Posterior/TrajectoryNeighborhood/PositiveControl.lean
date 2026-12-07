import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-! # Full one-time posterior hull control at the source common-centre budget -/
noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior
variable {θ : ℝ}
variable {ι : Type*} [Fintype ι]
variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ : ℝ}

/-- The actual normalized hull likelihood has nonzero partition, unit mass,
L2 control, genuine weighted moments, covariance and directional mean bounds. -/
theorem positiveTrajectory_hull_control (hT : PositiveTrajectoryTested θ prior s z u x L D Q δ)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / (((2*θ/5)) * min 1 L))) ≤ (2*θ/5)) :
    let μ := Channel.posterior prior s z
    let H := hullLikelihood prior s z u x σ c
    let Jkl := ∑ i, (InformationTheory.klDiv μ (Channel.posterior prior (u i) (x i))).toReal
    let ε := ‖c‖ * positiveTrajectoryBudget L D Q δ / ((2*θ/5))
    let M := 32 * interpolationRemainderConstant 2 * (∑ i, (σ i).re) * Jkl + 3584 * ε ^ 2
    ((∫ y, H y ∂μ) = 1 ∧
      partition μ (fun y => Complex.exp (hullExponent (trajCoeff σ c)
        (trajStat prior s z u x) y)) ≠ 0) ∧
    (MemLp (fun y => H y - 1) 2 μ ∧ (∫ y, ‖H y - 1‖ ^ 2 ∂μ) ≤ M) ∧
    (∀ θ'' : ℝ, θ'' + ‖c‖ ≤ ((2*θ/5)) →
      Integrable (fun y => ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y)) μ ∧
      (∫ y, ‖H y‖ * Real.exp (θ'' * channelExpMomentStatistic prior s z y) ∂μ) ≤
        4 * Real.exp (positiveTrajectoryBudget L D Q δ)) ∧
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
  have hθpos : 0 < θ := hT.theta_pos
  have hθle : θ ≤ 1 / 32 := hT.theta_le
  intro μ H Jkl ε M
  have hreg := hT.interpolationRegime hσ
  have hθ' : (0:ℝ) < (2*θ/5) := by have := hT.theta_pos; positivity
  have hθ1 : ((2*θ/5):ℝ) ≤ 1 := by have := hT.theta_le; linarith
  have hD' := hT.one_le_budget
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
  have hM4 := eulerOffsetTilt_hullControl_positive (μ := μ) Finset.univ σ
    (fun i => Channel.posterior prior (u i) (x i)) hreg
    (Channel.posteriorFluctuation prior s z) hUm hUμ hUν hcenter hT.scale_pos hcovμ hcovν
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
  have hZ0 : partition μ (fun y => normalizedDensity μ
      (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) y *
      Complex.exp (c * ((⟪z - Channel.posteriorMean prior s z,
        Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ))) ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hz1
    norm_num at hz1
  have hmass : (∫ y, H y ∂μ) = 1 := by
    rw [← integral_congr_ae hae]
    exact integral_normalizedDensity hZ0
  have hP : partition μ (fun y => Complex.exp (hullExponent (trajCoeff σ c)
      (trajStat prior s z u x) y)) ≠ 0 := by
    intro hzero
    dsimp only [μ] at hzero
    have hm := hmass
    change (∫ y, hullLikelihood prior s z u x σ c y ∂μ) = 1 at hm
    simp only [hullLikelihood, normalizedDensity, hzero, div_zero, integral_zero] at hm
    exact zero_ne_one hm
  refine ⟨⟨hmass, hP⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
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

end SqrtDiffusion.RhoJ.ExpG

