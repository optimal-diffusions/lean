import SqrtDiffusion.Posterior.TiltedHullControl.Interpolation

/-!
# Tilted-hull control: the Euler-offset tilt of the interpolation likelihood

Abstract core of `lem:trajectory-neighborhood`(a),(b): from the interpolation likelihood `H₀`
of `lem:posterior-interpolation` (tested posteriors `ν_i`, sector-admissible complex
coefficients) and the Euler-offset tilt `g = c ⟨r, U⟩`, we bound `Z_g = ∫ H₀ e^g`, the normalized
likelihood `H_u = H₀ e^g / Z_g`, its covariance, its mean offset and its weighted exponential
moment.

The statistic is `Θ = ‖U‖² + |⟨r, U⟩|` (`eulerTiltStatistic`); `U = Y_s - m_s` is the centred
fluctuation under `μ = ν_{s,z}`.  The exponential moment hypothesis is
`eq:common-exp-moment` at every tested law including `μ`.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι] {Ω κ : Type*} [MeasurableSpace Ω]

/-- The Euler-offset tilt exponent `g = c ⟨r, U⟩`, bounded by `‖c‖ Θ`. -/
theorem norm_eulerOffsetExponent_le (c : ℂ) (r u : EuclideanSpace ℝ ι) :
    ‖c * ((⟪r, u⟫ : ℝ) : ℂ)‖ ≤ ‖c‖ * eulerTiltStatistic r u := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (by unfold eulerTiltStatistic; nlinarith [sq_nonneg ‖u‖])
    (norm_nonneg _)

/-- **Tilted-hull control for the Euler-offset tilt** (`lem:trajectory-neighborhood`(a),(b)
from the point where `H₀` is controlled).

Setting: `μ = ν_{s,z}` and tested posteriors `νs i` (`i ∈ s`), related by sector-admissible
complex coefficients `σ_i` and a small reverse KL sum (`InterpolationRegime`); `U = Y_s - m_s` is
centred, square-integrable under every tested law, with covariance of every tested law at most
`L ≥ 1` (Frobenius norm).  Assume `eq:common-exp-moment`:
`∫ exp(θ Θ) dν ≤ exp D` for `Θ = ‖U‖² + |⟨r,U⟩|` at `μ` and every `νs i`, and that the tilt scalar `c`
is small: `64 ‖c‖ (D + log(16/θ)) ≤ θ` (`θ ≤ 1`).  Write
`H₀ = normalizedDensity μ (interpolationWeight s σ (llr νs_i μ))`, `Z_g = ∫ H₀ e^g`,
`H_u = H₀ e^g / Z_g` with `g = c ⟨r,U⟩`, `ε = ‖c‖ D/θ`, `J = ∑ KL(μ ‖ νs i)`.  Then
1. `|Z_g - 1| ≤ 32 ε ≤ 1/2`;
2. `H_u - 1 ∈ L²(μ)` and `‖H_u - 1‖² ≤ 32 C(K) σ̄ J + 3584 ε²`;
3. weighted exponential moments: `∫ |H_u| e^{θ'' Θ} dμ ≤ 4 e^D` whenever `θ'' + ‖c‖ ≤ θ`;
4. covariance: `|Cov_{H_u}(U)|_F ≤ 158 L`, and the same for `U + m` for every constant `m` (so for
   `Y_s = U + m_s`: the bilinear centred second moment is invariant under translation);
5. directional mean offset: for every real direction `v`, the modulus, real and imaginary parts of
   `∑ v_i E_μ[H_u U_i]` have square at most `(32 C(K) σ̄ J + 3584 ε²) ∫ ⟨v,U⟩² dμ`. -/
theorem eulerOffsetTilt_hullControl {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset κ) (σ : κ → ℂ) (νs : κ → Measure Ω) [∀ i, IsProbabilityMeasure (νs i)]
    {K σ₀ : ℝ} (hreg : InterpolationRegime μ s σ νs K σ₀)
    (U : Ω → EuclideanSpace ℝ ι) (hUm : Measurable U) (hUμ : MemLp U 2 μ)
    (hUν : ∀ i ∈ s, MemLp U 2 (νs i)) (hcenter : ∫ x, U x ∂μ = 0)
    {L : ℝ} (hL : 1 ≤ L)
    (hcovμ : Real.sqrt (frobeniusSq (realCenteredSecondMoment μ U)) ≤ L)
    (hcovν : ∀ i ∈ s, Real.sqrt (frobeniusSq (realCenteredSecondMoment (νs i) U)) ≤ L)
    (r : EuclideanSpace ℝ ι) {θ D : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hD : 1 ≤ D)
    (hexpμ : Integrable (fun x => Real.exp (θ * eulerTiltStatistic r (U x))) μ)
    (hmomμ : (∫ x, Real.exp (θ * eulerTiltStatistic r (U x)) ∂μ) ≤ Real.exp D)
    (hexpν : ∀ i ∈ s, Integrable (fun x => Real.exp (θ * eulerTiltStatistic r (U x))) (νs i))
    (hmomν : ∀ i ∈ s, (∫ x, Real.exp (θ * eulerTiltStatistic r (U x)) ∂νs i) ≤ Real.exp D)
    (c : ℂ) (hc : 64 * ‖c‖ * (D + Real.log (16 / θ)) ≤ θ) :
    let H₀ := normalizedDensity μ (interpolationWeight s σ (fun i => llr (νs i) μ))
    let Hu := normalizedDensity μ (fun x => H₀ x * Complex.exp (c * ((⟪r, U x⟫ : ℝ) : ℂ)))
    let J := ∑ i ∈ s, (InformationTheory.klDiv μ (νs i)).toReal
    let ε := ‖c‖ * D / θ
    (Integrable (fun x => H₀ x * Complex.exp (c * ((⟪r, U x⟫ : ℝ) : ℂ))) μ ∧
      ‖partition μ (fun x => H₀ x * Complex.exp (c * ((⟪r, U x⟫ : ℝ) : ℂ))) - 1‖ ≤ 32 * ε ∧
      (1 / 2 : ℝ) ≤ ‖partition μ (fun x => H₀ x * Complex.exp (c * ((⟪r, U x⟫ : ℝ) : ℂ)))‖) ∧
    (MemLp (fun x => Hu x - 1) 2 μ ∧
      (∫ x, ‖Hu x - 1‖ ^ 2 ∂μ) ≤
        32 * interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) * J + 3584 * ε ^ 2) ∧
    (∀ θ'' : ℝ, θ'' + ‖c‖ ≤ θ →
      Integrable (fun x => ‖Hu x‖ * Real.exp (θ'' * eulerTiltStatistic r (U x))) μ ∧
      (∫ x, ‖Hu x‖ * Real.exp (θ'' * eulerTiltStatistic r (U x)) ∂μ) ≤ 4 * Real.exp D) ∧
    (complexFrobeniusNorm (complexCenteredSecondMoment μ Hu U) ≤ 158 * L ∧
      ∀ m : EuclideanSpace ℝ ι,
        complexFrobeniusNorm (complexCenteredSecondMoment μ Hu (fun x => U x + m)) ≤ 158 * L) ∧
    (∀ v : EuclideanSpace ℝ ι,
      ‖∑ i, (v i : ℂ) * complexWeightedMean μ Hu U i‖ ^ 2 ≤
          (32 * interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) * J + 3584 * ε ^ 2) *
            ∫ x, ⟪v, U x⟫ ^ 2 ∂μ ∧
        (∑ i, v i * (complexWeightedMean μ Hu U i).re) ^ 2 ≤
          (32 * interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) * J + 3584 * ε ^ 2) *
            ∫ x, ⟪v, U x⟫ ^ 2 ∂μ ∧
        (∑ i, v i * (complexWeightedMean μ Hu U i).im) ^ 2 ≤
          (32 * interpolationRemainderConstant K * (∑ i ∈ s, (σ i).re) * J + 3584 * ε ^ 2) *
            ∫ x, ⟪v, U x⟫ ^ 2 ∂μ) := by
  intro H₀ Hu J ε
  dsimp only [H₀, Hu, J, ε]
  have hdom := interpolationHullDomination s σ νs hreg
  have hKnn := hreg.K_nonneg
  have hΘm : Measurable (fun x => eulerTiltStatistic r (U x)) := measurable_eulerTiltStatistic r hUm
  have hinner : Measurable (fun x => ⟪r, U x⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hUm
  have hgm : Measurable (fun x => c * ((⟪r, U x⟫ : ℝ) : ℂ)) :=
    measurable_const.mul hinner.complex_ofReal
  have hlog0 : 0 ≤ Real.log (16 / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
  have hb : 8 * ‖c‖ * D ≤ θ := by nlinarith [norm_nonneg c]
  have hε : ‖c‖ * D / θ ≤ 1 / 64 := by
    rw [div_le_iff₀ hθ]; nlinarith [norm_nonneg c]
  have hsmall : 16 * 2 * (‖c‖ * D / θ) ≤ 1 / 2 := by linarith
  have hlog : 64 * ‖c‖ * (D + Real.log (8 * 2 / θ)) ≤ θ := by
    rw [show (8 : ℝ) * 2 = 16 by norm_num]; exact hc
  -- tested moments
  have hmom : TiltedMoments μ (interpolationMixtureIndex s) (interpolationMixtureDensity μ νs)
      (fun x => eulerTiltStatistic r (U x)) (fun x => c * ((⟪r, U x⟫ : ℝ) : ℂ)) ‖c‖ θ D :=
    { Θ_measurable := hΘm
      Θ_nonneg := fun x => eulerTiltStatistic_nonneg r (U x)
      g_measurable := hgm
      b_nonneg := norm_nonneg c
      g_bound := fun x => norm_eulerOffsetExponent_le c r (U x)
      θ_pos := hθ
      one_le_D := hD
      exp_integrable := fun k hk => by
        cases k with
        | none =>
          rw [positiveWeightMeasure_interpolationMixtureDensity_none]; exact hexpμ
        | some i =>
          have hi : i ∈ s := by simpa [interpolationMixtureIndex] using hk
          rw [positiveWeightMeasure_interpolationMixtureDensity_some νs
            (hreg.reverse_absolutelyContinuous hi) (hreg.absolutelyContinuous i hi)]
          exact hexpν i hi
      exp_moment := fun k hk => by
        cases k with
        | none =>
          rw [positiveWeightMeasure_interpolationMixtureDensity_none]; exact hmomμ
        | some i =>
          have hi : i ∈ s := by simpa [interpolationMixtureIndex] using hk
          rw [positiveWeightMeasure_interpolationMixtureDensity_some νs
            (hreg.reverse_absolutelyContinuous hi) (hreg.absolutelyContinuous i hi)]
          exact hmomν i hi }
  -- T3's actual L² perturbation of the interpolation likelihood
  obtain ⟨h1, hL2, hη⟩ := normalized_interpolation_L2_of_uniform_KL s σ νs hreg.absolutelyContinuous
    hKnn hreg.cap hreg.re_nonneg hreg.im_le hreg.mass_le hreg.kl_small
  -- second moments about the common centre
  have hfin := (interpolationUniformKLThreshold_discharge s νs hKnn hreg.cap hreg.kl_small)
  have hmeanμ : realCoordinateMean μ U = 0 := by
    rw [realCoordinateMean_eq_integral U (hUμ.integrable (by norm_num)), hcenter]
  have hμsec : realCenteredSecondMoment μ U = secondMomentMatrix (μ := μ) U := by
    simp [realCenteredSecondMoment, hmeanμ]
  have hL0 : 0 ≤ L := by linarith
  have hsec : ∀ k ∈ interpolationMixtureIndex s, ∀ i j, Integrable (fun x => U x i * U x j)
      (positiveWeightMeasure μ (interpolationMixtureDensity μ νs k)) := by
    intro k hk i j
    cases k with
    | none =>
      rw [positiveWeightMeasure_interpolationMixtureDensity_none]
      exact integrable_real_coordinate_products U hUμ i j
    | some l =>
      have hl : l ∈ s := by simpa [interpolationMixtureIndex] using hk
      rw [positiveWeightMeasure_interpolationMixtureDensity_some νs
        (hreg.reverse_absolutelyContinuous hl) (hreg.absolutelyContinuous l hl)]
      exact integrable_real_coordinate_products U (hUν l hl) i j
  have hmoment : ∀ k ∈ interpolationMixtureIndex s, Real.sqrt (frobeniusSq
      (secondMomentMatrix (μ := positiveWeightMeasure μ (interpolationMixtureDensity μ νs k)) U))
      ≤ 5 * L := by
    intro k hk
    cases k with
    | none =>
      rw [positiveWeightMeasure_interpolationMixtureDensity_none, ← hμsec]
      linarith
    | some l =>
      have hl : l ∈ s := by simpa [interpolationMixtureIndex] using hk
      rw [positiveWeightMeasure_interpolationMixtureDensity_some νs
        (hreg.reverse_absolutelyContinuous hl) (hreg.absolutelyContinuous l hl)]
      have h5 := sqrt_reference_secondMoment_le_five U hUμ (hUν l hl) hL0 hcovμ (hcovν l hl)
        (hreg.absolutelyContinuous l hl) (hfin.1 l hl) (hfin.2.2 l hl)
      simpa only [hcenter, sub_zero] using h5
  have hUΘ : ∀ x, ‖U x‖ ^ 2 ≤ eulerTiltStatistic r (U x) := fun x => by
    unfold eulerTiltStatistic; linarith [abs_nonneg ⟪r, U x⟫]
  have hUmeas := hUm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hi, hb', hz⟩ := tilted_partition_control hdom hmom hb hsmall h1
    exact ⟨hi, by linarith, hz⟩
  · obtain ⟨hHL2, hHI⟩ := tilted_normalizedDensity_L2 hdom hmom hb hsmall h1 hL2 hη
    refine ⟨hHL2, hHI.trans (le_of_eq ?_)⟩
    ring
  · intro θ'' hθ''
    obtain ⟨hi, hI⟩ := tilted_exp_moment hdom hmom hb hsmall h1 hθ''
    exact ⟨hi, by linarith⟩
  · have h := tilted_covariance_explicit hdom hmom hθ1 hlog hsmall h1 U hUm hUΘ
      (L₂ := 5 * L) (by linarith) hsec hmoment
    have hcov : complexFrobeniusNorm (complexCenteredSecondMoment μ
        (normalizedDensity μ (fun x => normalizedDensity μ
          (interpolationWeight s σ (fun i => llr (νs i) μ)) x *
            Complex.exp (c * ((⟪r, U x⟫ : ℝ) : ℂ)))) U) ≤ 158 * L := by
      refine h.trans (le_of_eq ?_)
      ring
    refine ⟨hcov, fun m => ?_⟩
    -- translation invariance of the bilinear centred second moment
    obtain ⟨hHabs, -, habs, -, -⟩ := tilted_covariance hdom hmom hb hsmall h1 U hUm hUΘ
      (L₂ := 5 * L) (by linarith) hsec hmoment 0
    obtain ⟨hZint, -, hZ⟩ := tilted_partition_control hdom hmom hb hsmall h1
    have hZ0 : partition μ (fun y => normalizedDensity μ
        (interpolationWeight s σ (fun i => llr (νs i) μ)) y *
          Complex.exp (c * ((⟪r, U y⟫ : ℝ) : ℂ))) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hZ; norm_num at hZ
    have hHm := measurable_tilted_normalizedDensity hdom hmom
    have hUcoord : ∀ i, Measurable (fun x => U x i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUm
    have hHint := integrable_normalizedDensity hZint
    have hfirst := integrable_complex_weighted_first_of_second _ U hHm hUcoord hHabs habs
    have hnorm1 := integral_normalizedDensity hZ0
    have hshift := complexCenteredSecondMoment_sub_const _ U (-m) hHint hfirst hnorm1
    simp only [sub_neg_eq_add] at hshift
    rw [hshift]
    exact hcov
  · intro v
    obtain ⟨h1', h2', h3'⟩ := tilted_mean_loewner hdom hmom hb hsmall h1 hL2 hη U hUμ hcenter v
    refine ⟨?_, ?_, ?_⟩
    · convert h1' using 2; ring
    · convert h2' using 2; ring
    · convert h3' using 2; ring

end SqrtDiffusion.Posterior
