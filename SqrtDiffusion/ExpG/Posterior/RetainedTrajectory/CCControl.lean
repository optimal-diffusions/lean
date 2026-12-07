import SqrtDiffusion.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-!
# One-time hull control with a computed cache (N3c', part 2)

`lem:computed-neighborhood` at one time `u`.  Let `m̂` be a cached estimate with
`‖m̂ - m_s(z)‖ ≤ E_c` and `r̂_s = z - m̂`.  The likelihood of the posterior at the computed iterate
(`retainedTrajCCLikelihood`) is the interpolation likelihood `H₀` of the tested posteriors at the
computed auxiliary points, tilted by the Euler offset tilt `e^{ĝ_u}`, `ĝ_u = c_u ⟨r̂_s, U⟩`.

**Route.**  The perturbation of the residual is handled exactly as in the manuscript: Young's
inequality (`eulerTiltStatistic_young`, the two comparisons `eq:computed-residual-comparison`)
transfers the exponential moment bound for `Θ = |U|² + |r_s · U|` (the genuine tests
`PositiveTrajectoryTested`) to `Θ̂ = |U|² + |r̂_s · U|` at the exponent `(4*ϑ/15)` with the budget
`B̂ = B + E_c²/240`; the generic tilted-hull control `eulerOffsetTilt_hullControl_positive` (stated
for an arbitrary tilt direction) then applies with `r = r̂_s`.  (The alternative reduction to the exact
cache at a shifted base point does not work: the base shift `(v_u - 1)(m̂ - m_s)` depends on `u`, so
no single shifted starting point serves the whole trajectory.)
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior
variable {ϑ : ℝ}
variable {ι : Type*} [Fintype ι]

/-! ### Young comparison of the two statistics -/

section Moment

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

end Moment

/-! ### The computed likelihood and the interpolation likelihood -/

section Likelihood

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

end Likelihood

/-! ### The budget -/

/-- The common-centre budget of the computed statistic `Θ̂ = |U|² + |r̂_s · U|`:
`B̂ = B + E_c²/240`, where `B = positiveTrajectoryBudget L D Q δ` is the budget of
`Θ = |U|² + |r_s · U|` and `E_c` bounds the cache error `‖m̂ - m_s‖`.  (The exponent drops from
`(2*ϑ/5)` to `(4*ϑ/15)` because of the factor `3/2` of `eq:computed-residual-comparison`.) -/
def retainedTrajCCBudget (ϑ L D Q δ Ec : ℝ) : ℝ :=
  positiveTrajectoryBudget L D Q δ + (4*ϑ/15) * (1 / 2 * Ec ^ 2)

theorem one_le_retainedTrajCCBudget {L D Q δ Ec : ℝ} {κ : Type*} {ι : Type*} [Fintype ι]
    [Fintype κ] {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior] {s : ℝ}
    {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
    (hT : PositiveTrajectoryTested ϑ prior s z u x L D Q δ) :
    1 ≤ retainedTrajCCBudget ϑ L D Q δ Ec := by
  unfold retainedTrajCCBudget
  have hϑ := hT.theta_pos
  have : 0 ≤ (4 * ϑ / 15) * (1 / 2 * Ec ^ 2) := by positivity
  linarith [hT.one_le_budget]

/-! ### The common exponential moment at the computed residual -/

section Common

variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]
variable {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ Ec : ℝ}

/-- **`eq:common-exp-moment` for the computed residual** (the consequence of
`eq:computed-residual-comparison` stated in `lem:computed-neighborhood`): the statistic
`Θ̂ = |U|² + |r̂_s · U|`, `r̂_s = z - m̂`, has `E exp(Θ̂/120) ≤ e^{B̂}` under `ν_{s,z}` and under every
tested posterior. -/
theorem PositiveTrajectoryTested.common_exp_computed
    (hT : PositiveTrajectoryTested ϑ prior s z u x L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) :
    (Integrable (fun y => Real.exp (((4*ϑ/15)) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z) ∧
      (∫ y, Real.exp (((4*ϑ/15)) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂Channel.posterior prior s z) ≤
        Real.exp (retainedTrajCCBudget ϑ L D Q δ Ec)) ∧
    ∀ i, Integrable (fun y => Real.exp (((4*ϑ/15)) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior (u i) (x i)) ∧
      (∫ y, Real.exp (((4*ϑ/15)) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂Channel.posterior prior (u i) (x i)) ≤
        Real.exp (retainedTrajCCBudget ϑ L D Q δ Ec) := by
  have hcom := hT.common_exp
  have hϑ := hT.theta_pos
  have hdiff : ‖(z - mhat) - (z - Channel.posteriorMean prior s z)‖ ≤ Ec := by
    have : (z - mhat) - (z - Channel.posteriorMean prior s z) =
        -(mhat - Channel.posteriorMean prior s z) := by abel
    rw [this, norm_neg]; exact hmhat
  have hEc : 0 ≤ Ec := (norm_nonneg _).trans hmhat
  have hU := measurable_posteriorFluctuation (prior := prior) s z
  have key : ∀ (ν : Measure (EuclideanSpace ℝ ι)),
      Integrable (fun y => Real.exp (((2*ϑ/5)) * channelExpMomentStatistic prior s z y)) ν →
      (∫ y, Real.exp (((2*ϑ/5)) * channelExpMomentStatistic prior s z y) ∂ν) ≤
        Real.exp (positiveTrajectoryBudget L D Q δ) →
      Integrable (fun y => Real.exp (((4*ϑ/15)) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) ν ∧
      (∫ y, Real.exp (((4*ϑ/15)) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂ν) ≤
        Real.exp (retainedTrajCCBudget ϑ L D Q δ Ec) := by
    intro ν hi hm
    obtain ⟨h1, h2⟩ := integrable_and_integral_exp_statistic_young (ν := ν)
      (Channel.posteriorFluctuation prior s z) hU (z - Channel.posteriorMean prior s z) (z - mhat)
      (θ := (2*ϑ/5)) (θ' := (4*ϑ/15)) (D := positiveTrajectoryBudget L D Q δ) (by positivity)
      (by linarith) hi hm
    refine ⟨h1, h2.trans (Real.exp_le_exp.mpr ?_)⟩
    unfold retainedTrajCCBudget
    have : ‖(z - mhat) - (z - Channel.posteriorMean prior s z)‖ ^ 2 ≤ Ec ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    nlinarith
  exact ⟨key _ hcom.1.1 hcom.1.2, fun i => key _ (hcom.2 i).1 (hcom.2 i).2⟩

end Common

/-! ### The one-time hull control -/

section Control

variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]
variable {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ Ec : ℝ}

/-- **Hull control at one time with a computed cache** (`lem:computed-neighborhood`, parts (a), (b)
at one time).  Let the computed tested family satisfy `PositiveTrajectoryTested` (tested posteriors
`ν_{s,z}` and `ν_{u_i,x_i}` at the computed auxiliary points), let the cache satisfy
`‖m̂ - m_s(z)‖ ≤ E_c`, let `(σ, c)` be admissible (`HullCoefficients`) and the computed tilt small:
`64 ‖c‖ (B̂ + log(16/(((4*ϑ/15)) min{1,L}))) ≤ (4*ϑ/15)`.  With `μ = ν_{s,z}`, `Ĥ = retainedTrajCCLikelihood`
(tilt `e^{ĝ_u}`, `ĝ_u = c ⟨r̂_s, U⟩`, `r̂_s = z - m̂`), `Θ̂ = |U|² + |r̂_s · U|`,
`ε̂ = ‖c‖ B̂/((4*ϑ/15))`, `J = ∑ KL(μ ‖ ν_i)`, `M̂ = 32 C(2) (∑ Re σ_i) J + 3584 ε̂²`:

1. `∫ Ĥ dμ = 1` and the partition function is non-zero;
2. `Ĥ - 1 ∈ L²(μ)` and `∫ |Ĥ - 1|² ≤ M̂`;
3. for `θ'' + ‖c‖ ≤ (4*ϑ/15)`: `|Ĥ| e^{θ'' Θ̂}` is `μ`-integrable with integral `≤ 4 e^{B̂}`;
4. `|Cov_Ĥ(U)|_F ≤ 158 L`, also for `U + m`;
5. for every real direction `v`, the modulus, real and imaginary parts of `∑ v_i E_μ[Ĥ U_i]` have
   square at most `M̂ ∫ ⟨v,U⟩² dμ`. -/
theorem retainedTrajCC_hull_control (hT : PositiveTrajectoryTested ϑ prior s z u x L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15)) :
    let μ := Channel.posterior prior s z
    let H := retainedTrajCCLikelihood prior s z (z - mhat) u x σ c
    let Jkl := ∑ i, (InformationTheory.klDiv μ (Channel.posterior prior (u i) (x i))).toReal
    let ε := ‖c‖ * retainedTrajCCBudget ϑ L D Q δ Ec / ((4*ϑ/15))
    let M := 32 * interpolationRemainderConstant 2 * (∑ i, (σ i).re) * Jkl + 3584 * ε ^ 2
    ((∫ y, H y ∂μ) = 1 ∧
      partition μ (fun y => Complex.exp (hullExponent (trajCoeff σ c)
        (retainedTrajCCStat prior s z (z - mhat) u x) y)) ≠ 0) ∧
    (MemLp (fun y => H y - 1) 2 μ ∧ (∫ y, ‖H y - 1‖ ^ 2 ∂μ) ≤ M) ∧
    (∀ θ'' : ℝ, θ'' + ‖c‖ ≤ ((4*ϑ/15)) →
      Integrable (fun y => ‖H y‖ * Real.exp (θ'' * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) μ ∧
      (∫ y, ‖H y‖ * Real.exp (θ'' * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂μ) ≤
        4 * Real.exp (retainedTrajCCBudget ϑ L D Q δ Ec)) ∧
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
  have hθ' : (0 : ℝ) < (4*ϑ/15) := by have := hT.theta_pos; positivity
  have hθ1 : ((4*ϑ/15) : ℝ) ≤ 1 := by have := hT.theta_le; linarith
  have hD' := one_le_retainedTrajCCBudget (Ec := Ec) hT
  have hcom := hT.common_exp_computed hmhat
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
    (z - mhat) hθ' hθ1 hD'
    (hcom.1.1) (hcom.1.2) (fun i _ => (hcom.2 i).1) (fun i _ => (hcom.2 i).2) c hc
  have hH0 := (posteriorInterpolation_actual_L2 (hT.interpolationHyp hσ)).1
  have hae := retainedTrajCCLikelihood_ae_eq prior s z (z - mhat) u x σ c hH0
  obtain ⟨⟨hi1, hb1, hz1⟩, ⟨hL2, hL2b⟩, hexp, ⟨hcov, hcov'⟩, hmean⟩ := hM4
  have hnorm : ∀ᵐ y ∂μ, ‖normalizedDensity μ (fun y => normalizedDensity μ
        (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) y *
          Complex.exp (c * ((⟪z - mhat,
            Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ))) y‖ = ‖H y‖ := by
    filter_upwards [hae] with y hy
    rw [hy]
  have hZ0 : partition μ (fun y => normalizedDensity μ
      (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) y *
      Complex.exp (c * ((⟪z - mhat,
        Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ))) ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hz1
    norm_num at hz1
  have hmass : (∫ y, H y ∂μ) = 1 := by
    rw [← integral_congr_ae hae]
    exact integral_normalizedDensity hZ0
  have hP : partition μ (fun y => Complex.exp (hullExponent (trajCoeff σ c)
      (retainedTrajCCStat prior s z (z - mhat) u x) y)) ≠ 0 := by
    intro hzero
    dsimp only [μ] at hzero
    have hm := hmass
    change (∫ y, retainedTrajCCLikelihood prior s z (z - mhat) u x σ c y ∂μ) = 1 at hm
    simp only [retainedTrajCCLikelihood, normalizedDensity, hzero, div_zero, integral_zero] at hm
    exact zero_ne_one hm
  refine ⟨⟨hmass, hP⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact (hL2.ae_eq (by filter_upwards [hae] with y hy; rw [hy]))
  · rw [← integral_congr_ae (f := fun y => ‖normalizedDensity μ (fun y => normalizedDensity μ
        (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) y *
          Complex.exp (c * ((⟪z - mhat,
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

end Control

/-! ### The extra tilt and the exact-residual exponential moment -/

section Control

variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]
variable {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ Ec : ℝ}

/-- **The weighted exponential moment with the exact starting residual** (the second comparison of
`eq:computed-residual-comparison`, `lem:computed-neighborhood`): for `(3/2) θ + ‖c‖ ≤ (4*ϑ/15)`,
`∫ |Ĥ| e^{θ Θ} dν_{s,z} ≤ e^{θ E_c²/2} · 4 e^{B̂}` with `Θ = |U|² + |r_s · U|`, `r_s = z - m_s(z)`. -/
theorem retainedTrajCC_exp_moment_exact_residual (hT : PositiveTrajectoryTested ϑ prior s z u x L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (retainedTrajCCBudget ϑ L D Q δ Ec +
      Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15)) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : 3 / 2 * θ + ‖c‖ ≤ (4*ϑ/15)) :
    Integrable (fun y => ‖retainedTrajCCLikelihood prior s z (z - mhat) u x σ c y‖ *
        Real.exp (θ * channelExpMomentStatistic prior s z y)) (Channel.posterior prior s z) ∧
      (∫ y, ‖retainedTrajCCLikelihood prior s z (z - mhat) u x σ c y‖ *
          Real.exp (θ * channelExpMomentStatistic prior s z y) ∂Channel.posterior prior s z) ≤
        Real.exp (θ * (1 / 2 * Ec ^ 2)) * (4 * Real.exp (retainedTrajCCBudget ϑ L D Q δ Ec)) := by
  have hctl := (retainedTrajCC_hull_control hT hmhat hσ hc).2.2.1 (3 / 2 * θ) hθ
  obtain ⟨hI, hB⟩ := hctl
  set H := retainedTrajCCLikelihood prior s z (z - mhat) u x σ c with hH
  have hdiff : ‖(z - Channel.posteriorMean prior s z) - (z - mhat)‖ ≤ Ec := by
    have : (z - Channel.posteriorMean prior s z) - (z - mhat) = mhat - Channel.posteriorMean prior s z := by
      abel
    rw [this]; exact hmhat
  set k : ℝ := Real.exp (θ * (1 / 2 * Ec ^ 2)) with hk
  have hpt : ∀ y, ‖H y‖ * Real.exp (θ * channelExpMomentStatistic prior s z y) ≤
      k * (‖H y‖ * Real.exp (3 / 2 * θ * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) := by
    intro y
    have hy := eulerTiltStatistic_young (z - mhat) (z - Channel.posteriorMean prior s z)
      (Channel.posteriorFluctuation prior s z y)
    have hd2 : ‖(z - Channel.posteriorMean prior s z) - (z - mhat)‖ ^ 2 ≤ Ec ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have hexp : Real.exp (θ * channelExpMomentStatistic prior s z y) ≤
        k * Real.exp (3 / 2 * θ * eulerTiltStatistic (z - mhat)
          (Channel.posteriorFluctuation prior s z y)) := by
      rw [hk, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold channelExpMomentStatistic
      nlinarith [mul_le_mul_of_nonneg_left hy hθ0, mul_le_mul_of_nonneg_left hd2 hθ0]
    calc ‖H y‖ * Real.exp (θ * channelExpMomentStatistic prior s z y)
        ≤ ‖H y‖ * (k * Real.exp (3 / 2 * θ * eulerTiltStatistic (z - mhat)
          (Channel.posteriorFluctuation prior s z y))) :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = k * (‖H y‖ * Real.exp (3 / 2 * θ * eulerTiltStatistic (z - mhat)
          (Channel.posteriorFluctuation prior s z y))) := by ring
  have hHm : AEStronglyMeasurable H (Channel.posterior prior s z) := by
    have h1 := (retainedTrajCC_hull_control hT hmhat hσ hc).2.1.1.aestronglyMeasurable
    have h2 := h1.add (aestronglyMeasurable_const (b := (1 : ℂ)))
    refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [hH]
  have hmeas : AEStronglyMeasurable (fun y => ‖H y‖ * Real.exp (θ * channelExpMomentStatistic prior s z y))
      (Channel.posterior prior s z) :=
    hHm.norm.mul (((measurable_channelExpMomentStatistic (prior := prior) s z).const_mul θ).exp
      ).aestronglyMeasurable
  have hI' : Integrable (fun y => k * (‖H y‖ * Real.exp (3 / 2 * θ * eulerTiltStatistic (z - mhat)
      (Channel.posteriorFluctuation prior s z y)))) (Channel.posterior prior s z) := hI.const_mul k
  refine ⟨hI'.mono' hmeas (Filter.Eventually.of_forall fun y => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
    exact hpt y
  · calc (∫ y, ‖H y‖ * Real.exp (θ * channelExpMomentStatistic prior s z y)
          ∂Channel.posterior prior s z)
        ≤ ∫ y, k * (‖H y‖ * Real.exp (3 / 2 * θ * eulerTiltStatistic (z - mhat)
            (Channel.posteriorFluctuation prior s z y))) ∂Channel.posterior prior s z :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
            mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hI' (Filter.Eventually.of_forall hpt)
      _ = k * ∫ y, ‖H y‖ * Real.exp (3 / 2 * θ * eulerTiltStatistic (z - mhat)
            (Channel.posteriorFluctuation prior s z y)) ∂Channel.posterior prior s z :=
          integral_const_mul _ _
      _ ≤ k * (4 * Real.exp (retainedTrajCCBudget ϑ L D Q δ Ec)) :=
          mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)

end Control

end SqrtDiffusion.RhoJ.ExpG

