import SqrtDiffusion.Posterior.RetainedTrajectory.CCHull

/-!
# One-time hull control with a computed cache (N3c', part 2)

`lem:computed-neighborhood` at one time `u`.  Let `m̂` be a cached estimate with
`‖m̂ - m_s(z)‖ ≤ E_c` and `r̂_s = z - m̂`.  The likelihood of the posterior at the computed iterate
(`retainedTrajCCLikelihood`) is the interpolation likelihood `H₀` of the tested posteriors at the
computed auxiliary points, tilted by the Euler offset tilt `e^{ĝ_u}`, `ĝ_u = c_u ⟨r̂_s, U⟩`.

**Route.**  The perturbation of the residual is handled exactly as in the manuscript: Young's
inequality (`eulerTiltStatistic_young`, the two comparisons `eq:computed-residual-comparison`)
transfers the exponential moment bound for `Θ = |U|² + |r_s · U|` (the genuine tests
`PositiveTrajectoryTested`) to `Θ̂ = |U|² + |r̂_s · U|` at the exponent `1/120` with the budget
`B̂ = B + E_c²/240`; the generic tilted-hull control `eulerOffsetTilt_hullControl_positive` (stated
for an arbitrary tilt direction) then applies with `r = r̂_s`.  (The alternative reduction to the exact
cache at a shifted base point does not work: the base shift `(v_u - 1)(m̂ - m_s)` depends on `u`, so
no single shifted starting point serves the whole trajectory.)
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]

/-! ### Young comparison of the two statistics -/

/-- **`eq:computed-residual-comparison`** (both directions at once, as the roles of `r` and `r'` are
symmetric): `Θ(r') ≤ (3/2) Θ(r) + (1/2) ‖r' - r‖²`. -/
theorem eulerTiltStatistic_young (r r' U : EuclideanSpace ℝ ι) :
    eulerTiltStatistic r' U ≤ 3 / 2 * eulerTiltStatistic r U + 1 / 2 * ‖r' - r‖ ^ 2 := by
  unfold eulerTiltStatistic
  have h1 : |⟪r', U⟫| ≤ |⟪r, U⟫| + ‖r' - r‖ * ‖U‖ := by
    have e : ⟪r', U⟫ = ⟪r, U⟫ + ⟪r' - r, U⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [e]
    calc |⟪r, U⟫ + ⟪r' - r, U⟫| ≤ |⟪r, U⟫| + |⟪r' - r, U⟫| := abs_add_le _ _
      _ ≤ |⟪r, U⟫| + ‖r' - r‖ * ‖U‖ :=
        add_le_add_right (abs_real_inner_le_norm (r' - r) U) _
  nlinarith [sq_nonneg (‖r' - r‖ - ‖U‖), abs_nonneg ⟪r, U⟫, sq_nonneg ‖U‖]

section Moment

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Exponential moment transfer along the Young comparison: if
`E_ν exp(θ Θ(r)) ≤ e^D` and `(3/2) θ' ≤ θ`, then `E_ν exp(θ' Θ(r')) ≤ e^{θ' ‖r'-r‖²/2 + D}`
(with integrability). -/
theorem integrable_and_integral_exp_statistic_young (U : Ω → EuclideanSpace ℝ ι)
    (hU : Measurable U) (r r' : EuclideanSpace ℝ ι) {θ θ' D : ℝ} (hθ' : 0 ≤ θ')
    (hθ : 3 / 2 * θ' ≤ θ)
    (hint : Integrable (fun x => Real.exp (θ * eulerTiltStatistic r (U x))) ν)
    (hmom : (∫ x, Real.exp (θ * eulerTiltStatistic r (U x)) ∂ν) ≤ Real.exp D) :
    Integrable (fun x => Real.exp (θ' * eulerTiltStatistic r' (U x))) ν ∧
      (∫ x, Real.exp (θ' * eulerTiltStatistic r' (U x)) ∂ν) ≤
        Real.exp (θ' * (1 / 2 * ‖r' - r‖ ^ 2) + D) := by
  set c : ℝ := Real.exp (θ' * (1 / 2 * ‖r' - r‖ ^ 2)) with hc
  have hpt : ∀ x, Real.exp (θ' * eulerTiltStatistic r' (U x)) ≤
      c * Real.exp (θ * eulerTiltStatistic r (U x)) := by
    intro x
    rw [hc, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy := eulerTiltStatistic_young r r' (U x)
    have h0 := eulerTiltStatistic_nonneg r (U x)
    nlinarith [mul_le_mul_of_nonneg_left hy hθ']
  have hmeas : Measurable (fun x => Real.exp (θ' * eulerTiltStatistic r' (U x))) :=
    ((measurable_eulerTiltStatistic r' hU).const_mul θ').exp
  have hI : Integrable (fun x => c * Real.exp (θ * eulerTiltStatistic r (U x))) ν :=
    hint.const_mul c
  refine ⟨hI.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hpt x
  · calc (∫ x, Real.exp (θ' * eulerTiltStatistic r' (U x)) ∂ν)
        ≤ ∫ x, c * Real.exp (θ * eulerTiltStatistic r (U x)) ∂ν :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => Real.exp_nonneg _) hI
            (Filter.Eventually.of_forall hpt)
      _ = c * ∫ x, Real.exp (θ * eulerTiltStatistic r (U x)) ∂ν := integral_const_mul _ _
      _ ≤ c * Real.exp D := mul_le_mul_of_nonneg_left hmom (Real.exp_nonneg _)
      _ = Real.exp (θ' * (1 / 2 * ‖r' - r‖ ^ 2) + D) := by rw [hc, ← Real.exp_add]

end Moment

/-! ### The computed likelihood and the interpolation likelihood -/

section Likelihood

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]

/-- **The computed likelihood is `H₀ e^{ĝ_u}` normalized.**  With
`H₀ = normalizedDensity μ (interpolationWeight univ σ llr)` (`∫ H₀ = 1` is a hypothesis, proved for the
actual laws by `posteriorInterpolation_actual_L2`) and `ĝ_u = c ⟨r, U⟩` for the tilt direction `r`
(`r = r̂_s` for the computed cache). -/
theorem retainedTrajCCLikelihood_ae_eq (s : ℝ) (z r : EuclideanSpace ℝ ι) (u : κ → ℝ)
    (x : κ → EuclideanSpace ℝ ι) (σ : κ → ℂ) (c : ℂ)
    (hH0 : (∫ y, normalizedDensity (Channel.posterior prior s z)
      (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i))
        (Channel.posterior prior s z))) y ∂Channel.posterior prior s z) = 1) :
    normalizedDensity (Channel.posterior prior s z)
        (fun y => normalizedDensity (Channel.posterior prior s z)
          (interpolationWeight Finset.univ σ (fun i => llr (Channel.posterior prior (u i) (x i))
            (Channel.posterior prior s z))) y *
          Complex.exp (c * ((⟪r, Channel.posteriorFluctuation prior s z y⟫ : ℝ) : ℂ)))
        =ᵐ[Channel.posterior prior s z] retainedTrajCCLikelihood prior s z r u x σ c := by
  set μ := Channel.posterior prior s z with hμ
  set A : EuclideanSpace ℝ ι → ℂ := fun y => Complex.exp
    (∑ i ∈ (Finset.univ : Finset κ), σ i * ((channelTestedExponent prior s z (u i) (x i) y : ℝ) : ℂ))
    with hA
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
  set E0 : ℂ := ∑ i, σ i * ((∫ y', trajTestedExponent prior s z u x i y' ∂μ : ℝ) : ℂ) with hE0
  set k : ℂ := (partition μ A)⁻¹ * Complex.exp E0 with hk
  have hk0 : k ≠ 0 := mul_ne_zero (inv_ne_zero hPA) (Complex.exp_ne_zero _)
  have hw : (fun y => normalizedDensity μ (interpolationWeight Finset.univ σ
      (fun i => llr (Channel.posterior prior (u i) (x i)) μ)) y *
        Complex.exp (c * ((⟪r, U y⟫ : ℝ) : ℂ))) =ᵐ[μ]
      fun y => k * Complex.exp (hullExponent (trajCoeff σ c)
        (retainedTrajCCStat prior s z r u x) y) := by
    filter_upwards [hae] with y hy
    rw [hy]
    simp only [normalizedDensity, hk, hullExponent_retainedTrajCCStat]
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
        (hullExponent (trajCoeff σ c) (retainedTrajCCStat prior s z r u x) y)) :=
        normalizedDensity_congr_ae μ hw
    _ = normalizedDensity μ (fun y => Complex.exp
        (hullExponent (trajCoeff σ c) (retainedTrajCCStat prior s z r u x) y)) :=
        normalizedDensity_const_mul μ hk0 _
    _ = _ := rfl

end Likelihood

/-! ### The budget -/

/-- The common-centre budget of the computed statistic `Θ̂ = |U|² + |r̂_s · U|`:
`B̂ = B + E_c²/240`, where `B = positiveTrajectoryBudget L D Q δ` is the budget of
`Θ = |U|² + |r_s · U|` and `E_c` bounds the cache error `‖m̂ - m_s‖`.  (The exponent drops from
`1/80` to `1/120` because of the factor `3/2` of `eq:computed-residual-comparison`.) -/
def retainedTrajCCBudget (L D Q δ Ec : ℝ) : ℝ := positiveTrajectoryBudget L D Q δ + Ec ^ 2 / 240

theorem one_le_retainedTrajCCBudget {L D Q δ Ec : ℝ} {κ : Type*} {ι : Type*} [Fintype ι]
    [Fintype κ] {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior] {s : ℝ}
    {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ) :
    1 ≤ retainedTrajCCBudget L D Q δ Ec := by
  unfold retainedTrajCCBudget
  nlinarith [hT.one_le_budget, sq_nonneg Ec]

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
    (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec) :
    (Integrable (fun y => Real.exp ((1 / 120) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior s z) ∧
      (∫ y, Real.exp ((1 / 120) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂Channel.posterior prior s z) ≤
        Real.exp (retainedTrajCCBudget L D Q δ Ec)) ∧
    ∀ i, Integrable (fun y => Real.exp ((1 / 120) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) (Channel.posterior prior (u i) (x i)) ∧
      (∫ y, Real.exp ((1 / 120) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂Channel.posterior prior (u i) (x i)) ≤
        Real.exp (retainedTrajCCBudget L D Q δ Ec) := by
  have hcom := hT.common_exp
  have hdiff : ‖(z - mhat) - (z - Channel.posteriorMean prior s z)‖ ≤ Ec := by
    have : (z - mhat) - (z - Channel.posteriorMean prior s z) =
        -(mhat - Channel.posteriorMean prior s z) := by abel
    rw [this, norm_neg]; exact hmhat
  have hEc : 0 ≤ Ec := (norm_nonneg _).trans hmhat
  have hU := measurable_posteriorFluctuation (prior := prior) s z
  have key : ∀ (ν : Measure (EuclideanSpace ℝ ι)),
      Integrable (fun y => Real.exp ((1 / 80) * channelExpMomentStatistic prior s z y)) ν →
      (∫ y, Real.exp ((1 / 80) * channelExpMomentStatistic prior s z y) ∂ν) ≤
        Real.exp (positiveTrajectoryBudget L D Q δ) →
      Integrable (fun y => Real.exp ((1 / 120) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) ν ∧
      (∫ y, Real.exp ((1 / 120) * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂ν) ≤
        Real.exp (retainedTrajCCBudget L D Q δ Ec) := by
    intro ν hi hm
    obtain ⟨h1, h2⟩ := integrable_and_integral_exp_statistic_young (ν := ν)
      (Channel.posteriorFluctuation prior s z) hU (z - Channel.posteriorMean prior s z) (z - mhat)
      (θ := 1 / 80) (θ' := 1 / 120) (D := positiveTrajectoryBudget L D Q δ) (by norm_num)
      (by norm_num) hi hm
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
`64 ‖c‖ (B̂ + log(16/((1/120) min{1,L}))) ≤ 1/120`.  With `μ = ν_{s,z}`, `Ĥ = retainedTrajCCLikelihood`
(tilt `e^{ĝ_u}`, `ĝ_u = c ⟨r̂_s, U⟩`, `r̂_s = z - m̂`), `Θ̂ = |U|² + |r̂_s · U|`,
`ε̂ = ‖c‖ B̂/(1/120)`, `J = ∑ KL(μ ‖ ν_i)`, `M̂ = 32 C(2) (∑ Re σ_i) J + 3584 ε̂²`:

1. `∫ Ĥ dμ = 1` and the partition function is non-zero;
2. `Ĥ - 1 ∈ L²(μ)` and `∫ |Ĥ - 1|² ≤ M̂`;
3. for `θ'' + ‖c‖ ≤ 1/120`: `|Ĥ| e^{θ'' Θ̂}` is `μ`-integrable with integral `≤ 4 e^{B̂}`;
4. `|Cov_Ĥ(U)|_F ≤ 158 L`, also for `U + m`;
5. for every real direction `v`, the modulus, real and imaginary parts of `∑ v_i E_μ[Ĥ U_i]` have
   square at most `M̂ ∫ ⟨v,U⟩² dμ`. -/
theorem retainedTrajCC_hull_control (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120) :
    let μ := Channel.posterior prior s z
    let H := retainedTrajCCLikelihood prior s z (z - mhat) u x σ c
    let Jkl := ∑ i, (InformationTheory.klDiv μ (Channel.posterior prior (u i) (x i))).toReal
    let ε := ‖c‖ * retainedTrajCCBudget L D Q δ Ec / (1 / 120)
    let M := 32 * interpolationRemainderConstant 2 * (∑ i, (σ i).re) * Jkl + 3584 * ε ^ 2
    ((∫ y, H y ∂μ) = 1 ∧
      partition μ (fun y => Complex.exp (hullExponent (trajCoeff σ c)
        (retainedTrajCCStat prior s z (z - mhat) u x) y)) ≠ 0) ∧
    (MemLp (fun y => H y - 1) 2 μ ∧ (∫ y, ‖H y - 1‖ ^ 2 ∂μ) ≤ M) ∧
    (∀ θ'' : ℝ, θ'' + ‖c‖ ≤ (1 / 120) →
      Integrable (fun y => ‖H y‖ * Real.exp (θ'' * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y))) μ ∧
      (∫ y, ‖H y‖ * Real.exp (θ'' * eulerTiltStatistic (z - mhat)
        (Channel.posteriorFluctuation prior s z y)) ∂μ) ≤
        4 * Real.exp (retainedTrajCCBudget L D Q δ Ec)) ∧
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
  have hθ' : (0 : ℝ) < 1 / 120 := by norm_num
  have hθ1 : (1 / 120 : ℝ) ≤ 1 := by norm_num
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

/-- **The extra tilt is small.**  The difference of the exact and the computed Euler offset tilts,
`c ⟨r_s, U⟩ - c ⟨r̂_s, U⟩ = c ⟨m̂ - m_s, U⟩`, has modulus at most `‖c‖ E_c √Θ` with
`Θ = |U|² + |r_s · U|` (Cauchy–Schwarz and `|U| ≤ √Θ`). -/
theorem retainedTrajCC_extraTilt_le (z mhat m : EuclideanSpace ℝ ι) (U : EuclideanSpace ℝ ι) (c : ℂ)
    {Ec : ℝ} (hmhat : ‖mhat - m‖ ≤ Ec) :
    ‖c * ((⟪z - m, U⟫ : ℝ) : ℂ) - c * ((⟪z - mhat, U⟫ : ℝ) : ℂ)‖ ≤
      ‖c‖ * Ec * Real.sqrt (eulerTiltStatistic (z - m) U) := by
  have e : c * ((⟪z - m, U⟫ : ℝ) : ℂ) - c * ((⟪z - mhat, U⟫ : ℝ) : ℂ) =
      c * ((⟪mhat - m, U⟫ : ℝ) : ℂ) := by
    have : ⟪z - m, U⟫ - ⟪z - mhat, U⟫ = ⟪mhat - m, U⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    rw [← mul_sub, ← Complex.ofReal_sub, this]
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |⟪mhat - m, U⟫| ≤ Ec * Real.sqrt (eulerTiltStatistic (z - m) U) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hmhat (norm_le_sqrt_eulerTiltStatistic _ _) (norm_nonneg _)
        ((norm_nonneg _).trans hmhat))
  calc ‖c‖ * |⟪mhat - m, U⟫| ≤ ‖c‖ * (Ec * Real.sqrt (eulerTiltStatistic (z - m) U)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖c‖ * Ec * Real.sqrt (eulerTiltStatistic (z - m) U) := by ring

section Control

variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior]
variable {κ : Type*} [Fintype κ]
variable {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι}
  {L D Q δ Ec : ℝ}

/-- **The weighted exponential moment with the exact starting residual** (the second comparison of
`eq:computed-residual-comparison`, `lem:computed-neighborhood`): for `(3/2) θ + ‖c‖ ≤ 1/120`,
`∫ |Ĥ| e^{θ Θ} dν_{s,z} ≤ e^{θ E_c²/2} · 4 e^{B̂}` with `Θ = |U|² + |r_s · U|`, `r_s = z - m_s(z)`. -/
theorem retainedTrajCC_exp_moment_exact_residual (hT : PositiveTrajectoryTested prior s z u x L D Q δ)
    (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
    {σ : κ → ℂ} {c : ℂ} {cbar : ℝ} (hσ : HullCoefficients σ c cbar)
    (hc : 64 * ‖c‖ * (retainedTrajCCBudget L D Q δ Ec +
      Real.log (16 / ((1 / 120) * min 1 L))) ≤ 1 / 120) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : 3 / 2 * θ + ‖c‖ ≤ 1 / 120) :
    Integrable (fun y => ‖retainedTrajCCLikelihood prior s z (z - mhat) u x σ c y‖ *
        Real.exp (θ * channelExpMomentStatistic prior s z y)) (Channel.posterior prior s z) ∧
      (∫ y, ‖retainedTrajCCLikelihood prior s z (z - mhat) u x σ c y‖ *
          Real.exp (θ * channelExpMomentStatistic prior s z y) ∂Channel.posterior prior s z) ≤
        Real.exp (θ * (1 / 2 * Ec ^ 2)) * (4 * Real.exp (retainedTrajCCBudget L D Q δ Ec)) := by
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
      _ ≤ k * (4 * Real.exp (retainedTrajCCBudget L D Q δ Ec)) :=
          mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)

end Control

end SqrtDiffusion.Posterior
