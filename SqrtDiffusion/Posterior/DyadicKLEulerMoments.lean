import SqrtDiffusion.Posterior.DyadicKLCertificate
import SqrtDiffusion.Posterior.ExponentialMoments
import SqrtDiffusion.Posterior.PositiveSecondMoment
import SqrtDiffusion.Posterior.GaussianWeightedSecondMoment
import SqrtDiffusion.Tests.PosteriorMomentMatrixIntegral

/-!
# `lem:kl-euler-moments`: moments at the intermediate Euler points

Exact Euler trajectory (cache `m_s(z)`). If the starting posterior and the look-ahead posterior have
common-center second moments of Frobenius norm at most `L` and forward KL at most `ε`, then every real
Euler point between them has common-center second moment at most `e^ε (L + γ̄ T)` and forward KL at most
`ε + γ̄ B/c`, where `γ̄ = (v_+-1)²/2` bounds `γ_θ`.  See `docs/implementation/T5-dyadic-kl.md`, Section 4.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

/-! ### Elementary inequalities -/

theorem abs_exp_sub_one_le_mul (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have := Real.add_one_le_exp (-x)
    have hx : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  have h2 : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
  have h3 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at *
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    exact h1
  · rw [abs_of_nonpos hx] at *
    rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hx])]
    have : -x ≤ -x * Real.exp (-x) := by nlinarith
    linarith

/-! ### The tail estimate against an exponential moment -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- **Tail estimate.** For a probability measure with `E e^{cΘ} ≤ e^B`, `|H| ≤ Θ`, `0 ≤ V ≤ Θ`, and
`0 ≤ γ ≤ c/2`, `γB ≤ c/4`: `E |e^{γH} - 1| V ≤ γ (e (4B/c)² + (8/c)²)`. -/
theorem tail_abstract {Θ H V : Ω → ℝ} (hΘm : Measurable Θ) (hHm : Measurable H)
    (hVm : Measurable V) (hΘ0 : ∀ y, 0 ≤ Θ y) (hHΘ : ∀ y, |H y| ≤ Θ y)
    (hV0 : ∀ y, 0 ≤ V y) (hVΘ : ∀ y, V y ≤ Θ y)
    {c B γ : ℝ} (hc : 0 < c) (hγ0 : 0 ≤ γ) (hγc : γ ≤ c / 2) (hB0 : 0 ≤ B)
    (hγB : γ * B ≤ c / 4)
    (hI : Integrable (fun y => Real.exp (c * Θ y)) ν)
    (hmom : ∫ y, Real.exp (c * Θ y) ∂ν ≤ Real.exp B) :
    Integrable (fun y => |Real.exp (γ * H y) - 1| * V y) ν ∧
      ∫ y, |Real.exp (γ * H y) - 1| * V y ∂ν ≤
        γ * (Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2) := by
  have ha : 0 < c / 4 := by positivity
  -- pointwise bound
  have hpt : ∀ y, |Real.exp (γ * H y) - 1| * V y ≤ γ * (Θ y ^ (2 : ℝ) * Real.exp (γ * Θ y)) := by
    intro y
    have h1 := abs_exp_sub_one_le_mul (γ * H y)
    have hγH : |γ * H y| ≤ γ * Θ y := by
      rw [abs_mul, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (hHΘ y) hγ0
    have h2 : |Real.exp (γ * H y) - 1| ≤ γ * Θ y * Real.exp (γ * Θ y) :=
      h1.trans (mul_le_mul hγH (Real.exp_le_exp.mpr hγH) (Real.exp_nonneg _)
        (mul_nonneg hγ0 (hΘ0 y)))
    calc |Real.exp (γ * H y) - 1| * V y
        ≤ (γ * Θ y * Real.exp (γ * Θ y)) * Θ y :=
          mul_le_mul h2 (hVΘ y) (hV0 y) (mul_nonneg (mul_nonneg hγ0 (hΘ0 y)) (Real.exp_nonneg _))
      _ = γ * (Θ y ^ (2 : ℝ) * Real.exp (γ * Θ y)) := by
          rw [Real.rpow_two]; ring
  have hexp1 : Integrable (fun y => Real.exp ((γ + c / 4) * Θ y)) ν := by
    refine hI.mono' ((measurable_const.mul hΘm).exp.aestronglyMeasurable) ?_
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hΘ0 y))
  have hexp2 : Integrable (fun y => Real.exp ((γ + 2 * (c / 4)) * Θ y)) ν := by
    refine hI.mono' ((measurable_const.mul hΘm).exp.aestronglyMeasurable) ?_
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hΘ0 y))
  have hint := integrable_rpow_mul_exp_of_exponential (μ := ν) hΘm hΘ0 (p := 2) (a := c / 4)
    (b := γ) (by norm_num) ha hexp1
  have hK : ∫ y, Real.exp ((γ + 2 * (c / 4)) * Θ y) ∂ν ≤ Real.exp B := by
    refine (integral_mono hexp2 hI (fun y => ?_)).trans hmom
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hΘ0 y))
  have hsplit := integral_rpow_mul_exp_le_split (μ := ν) hΘm hΘ0 (p := 2) (a := c / 4) (b := γ)
    (R := 4 * B / c) (K := B) (by norm_num) ha hγ0 (by positivity) hexp2 hK
  have hR : B - c / 4 * (4 * B / c) = 0 := by field_simp; ring
  rw [hR, Real.exp_zero, mul_one, Real.rpow_two] at hsplit
  have hmf : momentFactor 2 (c / 4) = (8 / c) ^ 2 := by
    unfold momentFactor
    rw [Real.rpow_two]
    congr 1
    field_simp
    ring
  rw [hmf] at hsplit
  have hγR : γ * (4 * B / c) ≤ 1 := by
    have : γ * (4 * B / c) = 4 * (γ * B) / c := by ring
    rw [this, div_le_one hc]
    linarith
  have hexpR : Real.exp (γ * (4 * B / c)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hγR
  have hRsq : 0 ≤ (4 * B / c) ^ 2 := sq_nonneg _
  have hbound : ∫ y, Θ y ^ (2 : ℝ) * Real.exp (γ * Θ y) ∂ν ≤
      Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2 := by
    refine hsplit.trans ?_
    have := mul_le_mul_of_nonneg_left hexpR hRsq
    linarith
  have hg_meas : Measurable (fun y => |Real.exp (γ * H y) - 1| * V y) := by
    have h1 : Measurable (fun y => Real.exp (γ * H y) - 1) :=
      (Real.measurable_exp.comp (hHm.const_mul γ)).sub_const 1
    exact (continuous_abs.measurable.comp h1).mul hVm
  refine ⟨?_, ?_⟩
  · refine (hint.const_mul γ).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hV0 y))]
    exact hpt y
  · calc ∫ y, |Real.exp (γ * H y) - 1| * V y ∂ν
        ≤ ∫ y, γ * (Θ y ^ (2 : ℝ) * Real.exp (γ * Θ y)) ∂ν := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
            mul_nonneg (abs_nonneg _) (hV0 y)) (hint.const_mul γ)
            (Filter.Eventually.of_forall hpt)
      _ = γ * ∫ y, Θ y ^ (2 : ℝ) * Real.exp (γ * Θ y) ∂ν := integral_const_mul _ _
      _ ≤ γ * (Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2) :=
          mul_le_mul_of_nonneg_left hbound hγ0

end Tail


theorem exp_mul_le_one_sub_add {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x : ℝ) :
    Real.exp (θ * x) ≤ (1 - θ) + θ * Real.exp x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
    (sub_nonneg.mpr hθ1) hθ0 (by ring : 1 - θ + θ = 1)
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using h

/-! ### The exact cache `m̂ = m_s(z)` -/

section Exact

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {vp : ℝ}

theorem klH_exact_abs_le (y : EuclideanSpace ℝ ι) :
    |klH s z (Channel.posteriorMean prior s z) y| ≤ channelExpMomentStatistic prior s z y := by
  have h := abs_inner_residual_le (prior := prior) s z (Channel.posteriorMean prior s z) y
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero] at h
  exact h

theorem fluctuation_sq_le_exact (y : EuclideanSpace ℝ ι) :
    ‖Tests.cachedSignal s (Channel.posteriorMean prior s z) y‖ ^ 2 ≤
      channelExpMomentStatistic prior s z y :=
  fluctuation_sq_le_statistic (prior := prior) s z y

theorem integral_klH_exact :
    ∫ y, klH s z (Channel.posteriorMean prior s z) y ∂Channel.posterior prior s z = 0 := by
  have hU : Integrable (Channel.posteriorFluctuation prior s z) (Channel.posterior prior s z) :=
    (((Channel.memLp_posterior_nat prior s z 2).const_smul (Real.exp s)).sub
      (memLp_const _)).integrable (by norm_num)
  change ∫ y, ⟪Tests.cachedResidual z (Channel.posteriorMean prior s z),
    Channel.posteriorFluctuation prior s z y⟫ ∂Channel.posterior prior s z = 0
  rw [integral_inner hU, Channel.integral_posteriorFluctuation, inner_zero_right]

/-- **Pointwise domination of the Euler density** (`d_θ ≤ e^{θ KL_1}[(1-θ)+θ d_1] e^{γ_θ H}`):
weighted AM-GM for the geometric part, Jensen for the normalizer. -/
theorem klDensity_le_mixture (hvp : 1 ≤ vp) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (y : EuclideanSpace ℝ ι) :
    Real.exp (klExponent s z (Channel.posteriorMean prior s z) vp θ y) /
        (∫ w, Real.exp (klExponent s z (Channel.posteriorMean prior s z) vp θ w)
          ∂Channel.posterior prior s z) ≤
      Real.exp (θ * klPhiEntropy prior s z (Channel.posteriorMean prior s z) vp 1) *
        ((1 - θ) + θ * (Real.exp (klPhi s z (Channel.posteriorMean prior s z) vp y) /
          ∫ w, Real.exp (klPhi s z (Channel.posteriorMean prior s z) vp w)
            ∂Channel.posterior prior s z)) *
        Real.exp (klGamma vp θ * klH s z (Channel.posteriorMean prior s z) y) := by
  set mS := Channel.posteriorMean prior s z with hmS
  set μ := Channel.posterior prior s z with hμ
  set a0 := ∫ w, klPhi s z mS vp w ∂μ with ha0
  set Z1 := ∫ w, Real.exp (klPhi s z mS vp w) ∂μ with hZ1
  set Zθ := ∫ w, Real.exp (klExponent s z mS vp θ w) ∂μ with hZθ
  have hexp1 : Integrable (fun y => Real.exp (klPhi s z mS vp y)) μ := by
    simpa only [klExponent_one hvp] using integrable_exp_klExponent prior hvp (zero_le_one' ℝ)
  have hZ1pos : 0 < Z1 := integral_exp_pos hexp1
  have hexpθ : Integrable (fun y => Real.exp (klExponent s z mS vp θ y)) μ :=
    integrable_exp_klExponent prior hvp hθ0
  have hZθ_ge : Real.exp (θ * a0) ≤ Zθ := by
    have hJ := exp_integral_le_integral_exp_real (μ := μ) (klExponent s z mS vp θ)
      (integrable_klExponent prior s z θ) hexpθ
    have hint : ∫ w, klExponent s z mS vp θ w ∂μ = θ * a0 := by
      unfold klExponent
      rw [integral_add ((integrable_klPhi prior s z).const_mul θ)
        ((integrable_klH prior s z).const_mul _), integral_const_mul, integral_const_mul,
        integral_klH_exact prior]
      ring
    rw [hint] at hJ
    exact hJ
  have hZθpos : 0 < Zθ := integral_exp_pos hexpθ
  have hKL1 : klPhiEntropy prior s z mS vp 1 = Real.log Z1 - a0 := klEntropy_one prior hvp
  -- geometric part
  have hgeo : Real.exp (θ * klPhi s z mS vp y) ≤
      ((1 - θ) + θ * (Real.exp (klPhi s z mS vp y) / Z1)) * Real.exp (θ * Real.log Z1) := by
    have h1 := exp_mul_le_one_sub_add hθ0 hθ1 (klPhi s z mS vp y - Real.log Z1)
    have h2 : Real.exp (klPhi s z mS vp y - Real.log Z1) = Real.exp (klPhi s z mS vp y) / Z1 := by
      rw [Real.exp_sub, Real.exp_log hZ1pos]
    rw [h2] at h1
    have h3 : Real.exp (θ * klPhi s z mS vp y) =
        Real.exp (θ * (klPhi s z mS vp y - Real.log Z1)) * Real.exp (θ * Real.log Z1) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  have hnum : Real.exp (klExponent s z mS vp θ y) =
      Real.exp (θ * klPhi s z mS vp y) * Real.exp (klGamma vp θ * klH s z mS y) := by
    rw [← Real.exp_add]; rfl
  have hden : Real.exp (θ * a0) ≤ Zθ := hZθ_ge
  rw [div_le_iff₀ hZθpos]
  have hKexp : Real.exp (θ * klPhiEntropy prior s z mS vp 1) =
      Real.exp (θ * Real.log Z1) * Real.exp (-(θ * a0)) := by
    rw [← Real.exp_add, hKL1]; congr 1; ring
  rw [hnum, hKexp]
  have hE0 : 0 ≤ Real.exp (klGamma vp θ * klH s z mS y) := Real.exp_nonneg _
  have hmix : 0 ≤ (1 - θ) + θ * (Real.exp (klPhi s z mS vp y) / Z1) := by
    have : 0 ≤ Real.exp (klPhi s z mS vp y) / Z1 := by positivity
    nlinarith
  have hnegexp : Real.exp (-(θ * a0)) * Real.exp (θ * a0) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (θ * klPhi s z mS vp y) * Real.exp (klGamma vp θ * klH s z mS y)
      ≤ (((1 - θ) + θ * (Real.exp (klPhi s z mS vp y) / Z1)) * Real.exp (θ * Real.log Z1)) *
          Real.exp (klGamma vp θ * klH s z mS y) := mul_le_mul_of_nonneg_right hgeo hE0
    _ = (Real.exp (θ * Real.log Z1) * Real.exp (-(θ * a0)) *
          ((1 - θ) + θ * (Real.exp (klPhi s z mS vp y) / Z1)) *
          Real.exp (klGamma vp θ * klH s z mS y)) * Real.exp (θ * a0) := by
        have : Real.exp (θ * Real.log Z1) * Real.exp (-(θ * a0)) * Real.exp (θ * a0) =
            Real.exp (θ * Real.log Z1) := by
          rw [mul_assoc, hnegexp, mul_one]
        calc _ = ((1 - θ) + θ * (Real.exp (klPhi s z mS vp y) / Z1)) *
            Real.exp (klGamma vp θ * klH s z mS y) *
            (Real.exp (θ * Real.log Z1) * Real.exp (-(θ * a0)) * Real.exp (θ * a0)) := by
              rw [this]; ring
          _ = _ := by ring
    _ ≤ (Real.exp (θ * Real.log Z1) * Real.exp (-(θ * a0)) *
          ((1 - θ) + θ * (Real.exp (klPhi s z mS vp y) / Z1)) *
          Real.exp (klGamma vp θ * klH s z mS y)) * Zθ := by
        apply mul_le_mul_of_nonneg_left hden
        positivity

end Exact


/-! ### The abstract second-moment domination -/

section Abstract

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem integrable_mix {d1 : Ω → ℝ} (hd1m : Measurable d1) (hd10 : ∀ y, 0 ≤ d1 y)
    {F : Ω → ℝ} (θ : ℝ) (hFμ : Integrable F μ)
    (hFν : Integrable F (positiveWeightMeasure μ d1)) :
    Integrable (fun y => ((1 - θ) + θ * d1 y) * F y) μ ∧
      ∫ y, ((1 - θ) + θ * d1 y) * F y ∂μ =
        (1 - θ) * ∫ y, F y ∂μ + θ * ∫ y, F y ∂(positiveWeightMeasure μ d1) := by
  have hw : Integrable (fun y => d1 y * F y) μ := by
    have := (integrable_withDensity_iff_integrable_smul' hd1m.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp hFν
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal (hd10 y)]
  have hint : ∫ y, F y ∂(positiveWeightMeasure μ d1) = ∫ y, d1 y * F y ∂μ := by
    rw [integral_positiveWeightMeasure_eq_weighted d1 F hd1m (Filter.Eventually.of_forall hd10)]
    rfl
  have hform : (fun y => ((1 - θ) + θ * d1 y) * F y) =
      fun y => (1 - θ) * F y + θ * (d1 y * F y) := by
    funext y; ring
  rw [hform]
  refine ⟨(hFμ.const_mul _).add (hw.const_mul _), ?_⟩
  rw [integral_add (hFμ.const_mul _) (hw.const_mul _), integral_const_mul, integral_const_mul, hint]

/-- **Second moment of a dominated Euler density.** Let `ν₁ = d₁μ` and let `d` be a density with
`0 ≤ d ≤ κ₀[(1-θ)+θd₁](1+w)`.  If `ν₀ = μ` and `ν₁` have second moments (about the origin of `U`) of
Frobenius norm at most `L`, and `w‖U‖²` has mean at most `G` under both, then the second moment of
`dμ` has Frobenius norm at most `κ₀(L+G)`. -/
theorem sqrt_frobeniusSq_dominated_le {U : Ω → EuclideanSpace ℝ ι} (hUm : Measurable U)
    {d1 d w : Ω → ℝ} (hd1m : Measurable d1) (hd10 : ∀ y, 0 ≤ d1 y)
    (hdm : Measurable d) (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y)
    [IsProbabilityMeasure (positiveWeightMeasure μ d1)]
    (hU2μ : MemLp U 2 μ) (hU2ν : MemLp U 2 (positiveWeightMeasure μ d1))
    {θ κ0 L G : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hκ0 : 0 ≤ κ0)
    (hd0 : ∀ y, 0 ≤ d y)
    (hdle : ∀ y, d y ≤ κ0 * ((1 - θ) + θ * d1 y) * (1 + w y))
    (hgμ : Integrable (fun y => w y * ‖U y‖ ^ 2) μ)
    (hgν : Integrable (fun y => w y * ‖U y‖ ^ 2) (positiveWeightMeasure μ d1))
    (hGμ : ∫ y, w y * ‖U y‖ ^ 2 ∂μ ≤ G)
    (hGν : ∫ y, w y * ‖U y‖ ^ 2 ∂(positiveWeightMeasure μ d1) ≤ G)
    (hA0 : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := μ) U)) ≤ L)
    (hA1 : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := positiveWeightMeasure μ d1) U)) ≤ L) :
    Real.sqrt (frobeniusSq (realWeightedSecondMoment μ d U)) ≤ κ0 * (L + G) := by
  set ν := positiveWeightMeasure μ d1 with hν
  have hUc (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hUm
  have hmix0 : ∀ y, 0 ≤ (1 - θ) + θ * d1 y := fun y => by
    have := hd10 y; nlinarith
  have hVμ : Integrable (fun y => ‖U y‖ ^ 2) μ := hU2μ.integrable_norm_pow'
  have hVν : Integrable (fun y => ‖U y‖ ^ 2) ν := hU2ν.integrable_norm_pow'
  obtain ⟨hmV, -⟩ := integrable_mix hd1m hd10 θ hVμ hVν
  obtain ⟨hmg, hmgint⟩ := integrable_mix hd1m hd10 θ hgμ hgν
  -- weights
  set ra : Ω → ℝ := fun y => κ0 * ((1 - θ) + θ * d1 y) with hra
  set rb : Ω → ℝ := fun y => κ0 * ((1 - θ) + θ * d1 y) * w y with hrb
  have hra0 : ∀ y, 0 ≤ ra y := fun y => mul_nonneg hκ0 (hmix0 y)
  have hrb0 : ∀ y, 0 ≤ rb y := fun y => mul_nonneg (mul_nonneg hκ0 (hmix0 y)) (hw0 y)
  have ham : Measurable ra := by
    simp only [hra]; exact measurable_const.mul (measurable_const.add (hd1m.const_mul θ))
  have hbm : Measurable rb := by
    simp only [hrb]; exact (measurable_const.mul (measurable_const.add (hd1m.const_mul θ))).mul hwm
  have hraV : Integrable (fun y => |ra y| * ‖U y‖ ^ 2) μ := by
    refine (hmV.const_mul κ0).congr (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce; rw [abs_of_nonneg (hra0 y)]; simp only [hra]; ring
  have hrbV : Integrable (fun y => |rb y| * ‖U y‖ ^ 2) μ := by
    refine (hmg.const_mul κ0).congr (Filter.Eventually.of_forall fun y => ?_)
    beta_reduce; rw [abs_of_nonneg (hrb0 y)]; simp only [hrb]; ring
  have hra_ij := integrable_coordinate_product_of_weighted_norm_sq ra U ham hUm hraV
  have hrb_ij := integrable_coordinate_product_of_weighted_norm_sq rb U hbm hUm hrbV
  -- domination of d by ra + rb
  have hle : ∀ y, 0 ≤ d y ∧ d y ≤ ra y + rb y := fun y =>
    ⟨hd0 y, (hdle y).trans (le_of_eq (by simp only [hra, hrb]; ring))⟩
  have hs_ij : ∀ i j, Integrable (fun x => (ra x + rb x) * (U x i * U x j)) μ := by
    intro i j
    refine ((hra_ij i j).add (hrb_ij i j)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  have hmono := sqrt_frobeniusSq_realWeightedSecondMoment_mono_of_le d (fun x => ra x + rb x) U
    hdm hUc hs_ij (Filter.Eventually.of_forall hle)
  -- split the sum
  have hsplit : realWeightedSecondMoment μ (fun x => ra x + rb x) U =
      fun i j => realWeightedSecondMoment μ ra U i j + realWeightedSecondMoment μ rb U i j := by
    ext i j
    unfold realWeightedSecondMoment
    simp_rw [add_mul]
    exact integral_add (hra_ij i j) (hrb_ij i j)
  have htri := sqrt_frobeniusSq_add_le (realWeightedSecondMoment μ ra U)
    (realWeightedSecondMoment μ rb U)
  rw [← hsplit] at htri
  -- tail
  have htail : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ rb U)) ≤ κ0 * G := by
    refine (sqrt_frobeniusSq_realWeightedSecondMoment_le_integral rb U hbm hUm hrbV).trans ?_
    have heq : ∫ y, |rb y| * ‖U y‖ ^ 2 ∂μ =
        κ0 * ∫ y, ((1 - θ) + θ * d1 y) * (w y * ‖U y‖ ^ 2) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      beta_reduce; rw [abs_of_nonneg (hrb0 y)]; simp only [hrb]; ring
    rw [heq, hmgint]
    have h1 := mul_le_mul_of_nonneg_left hGμ (sub_nonneg.mpr hθ1)
    have h2 := mul_le_mul_of_nonneg_left hGν hθ0
    have h3 : (1 - θ) * G + θ * G = G := by ring
    exact mul_le_mul_of_nonneg_left (by linarith) hκ0
  -- the main part
  have hmain : Real.sqrt (frobeniusSq (realWeightedSecondMoment μ ra U)) ≤ κ0 * L := by
    set ψ : ℕ → Ω → ℝ := fun k => if k = 0 then (fun _ => (1 : ℝ)) else d1 with hψdef
    set α : ℕ → ℝ := fun k => if k = 0 then κ0 * (1 - θ) else κ0 * θ with hαdef
    have hψ : ∀ k ∈ Finset.range 2, ∀ i j,
        Integrable (fun x => ψ k x * (U x i * U x j)) μ := by
      intro k hk i j
      have hk' : k = 0 ∨ k = 1 := by
        have := Finset.mem_range.mp hk; omega
      rcases hk' with rfl | rfl
      · simpa [hψdef] using integrable_real_coordinate_products U hU2μ i j
      · have := (integrable_withDensity_iff_integrable_smul' hd1m.ennreal_ofReal
          (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp
          (integrable_real_coordinate_products U hU2ν i j)
        refine this.congr (Filter.Eventually.of_forall fun y => ?_)
        simp [hψdef, ENNReal.toReal_ofReal (hd10 y)]
    have hα : ∀ k ∈ Finset.range 2, 0 ≤ α k := by
      intro k hk
      have hk' : k = 0 ∨ k = 1 := by
        have := Finset.mem_range.mp hk; omega
      rcases hk' with rfl | rfl
      · simpa [hαdef] using mul_nonneg hκ0 (sub_nonneg.mpr hθ1)
      · simpa [hαdef] using mul_nonneg hκ0 hθ0
    have hmixle := sqrt_frobeniusSq_realWeightedSecondMoment_mixture_le (μ := μ) (Finset.range 2)
      α ψ U hα hψ
    have hfun : (fun x => ∑ k ∈ Finset.range 2, α k * ψ k x) = ra := by
      funext y
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hra, hαdef, hψdef]
      simp
      ring
    rw [hfun] at hmixle
    refine hmixle.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hαdef, hψdef]
    simp only [ite_true, one_ne_zero, ite_false, zero_add]
    have hM0 : realWeightedSecondMoment μ (fun _ => (1 : ℝ)) U = secondMomentMatrix (μ := μ) U := by
      ext i j; simp [realWeightedSecondMoment, secondMomentMatrix]
    have hM1 : realWeightedSecondMoment μ d1 U = secondMomentMatrix (μ := ν) U :=
      realWeightedSecondMoment_eq_secondMomentMatrix d1 U hd1m (Filter.Eventually.of_forall hd10)
    rw [hM0, hM1]
    have h1 := mul_le_mul_of_nonneg_left hA0 (mul_nonneg hκ0 (sub_nonneg.mpr hθ1))
    have h2 := mul_le_mul_of_nonneg_left hA1 (mul_nonneg hκ0 hθ0)
    nlinarith
  linarith

end Abstract


/-! ### Concrete assembly -/

section Assembly

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {vp : ℝ}

/-- The density of `ν_θ` relative to `ν_0 = posterior s z`. -/
def klDensity (s : ℝ) (z mhat : EuclideanSpace ℝ ι) (vp θ : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (klExponent s z mhat vp θ y) /
    ∫ w, Real.exp (klExponent s z mhat vp θ w) ∂Channel.posterior prior s z

theorem klPosterior_eq_weight (hvp : 1 ≤ vp) {θ : ℝ} (hθ : 0 ≤ θ) (mhat : EuclideanSpace ℝ ι) :
    klPosterior prior s z mhat vp θ =
      positiveWeightMeasure (Channel.posterior prior s z) (klDensity prior s z mhat vp θ) := by
  rw [klPosterior_eq_tilted prior hvp hθ]
  rfl

theorem measurable_klH (s : ℝ) (z mhat : EuclideanSpace ℝ ι) : Measurable (klH s z mhat) := by
  unfold klH Tests.cachedSignal
  fun_prop

theorem measurable_klPhi (s : ℝ) (z mhat : EuclideanSpace ℝ ι) (vp : ℝ) :
    Measurable (klPhi s z mhat vp) := by
  unfold klPhi Tests.cachedMixedTimeExponent Tests.cachedSignal
  fun_prop

theorem measurable_klExponent (s : ℝ) (z mhat : EuclideanSpace ℝ ι) (vp θ : ℝ) :
    Measurable (klExponent s z mhat vp θ) := by
  unfold klExponent
  exact ((measurable_klPhi s z mhat vp).const_mul θ).add ((measurable_klH s z mhat).const_mul _)

theorem measurable_klDensity (s : ℝ) (z mhat : EuclideanSpace ℝ ι) (vp θ : ℝ) :
    Measurable (klDensity prior s z mhat vp θ) := by
  unfold klDensity
  exact (Real.measurable_exp.comp (measurable_klExponent s z mhat vp θ)).div_const _

theorem klDensity_nonneg (s : ℝ) (z mhat : EuclideanSpace ℝ ι) (vp θ : ℝ) (y : EuclideanSpace ℝ ι) :
    0 ≤ klDensity prior s z mhat vp θ y := by
  unfold klDensity
  have : 0 ≤ ∫ w, Real.exp (klExponent s z mhat vp θ w) ∂Channel.posterior prior s z :=
    integral_nonneg fun w => (Real.exp_pos _).le
  positivity

theorem klDensity_one (hvp : 1 ≤ vp) (mhat : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    klDensity prior s z mhat vp 1 y =
      Real.exp (klPhi s z mhat vp y) / ∫ w, Real.exp (klPhi s z mhat vp w) ∂Channel.posterior prior s z := by
  unfold klDensity
  rw [klExponent_one hvp]


theorem one_le_forwardMomentsConst (κ : ℝ) : 1 ≤ forwardMomentsConst κ := by
  have h2 := forwardMomentsStartConst_two_le κ
  have : 3 * forwardMomentsStartConst κ + 1 ≤ forwardMomentsConst κ := le_max_left _ _
  linarith

theorem forwardMomentsExp_le (κ : ℝ) (hκ : 0 < κ) : forwardMomentsExp κ ≤ κ := by
  have h1 : forwardMomentsStartExp κ ≤ κ / 4 := forwardMomentsStartExp_le_quarter κ
  have h2 : 0 < forwardMomentsStartExp κ := forwardMomentsStartExp_pos hκ
  have : forwardMomentsExp κ = forwardMomentsStartExp κ / 12 := rfl
  rw [this]
  linarith

/-- **`lem:kl-euler-moments`** (second moments, raw form). -/
theorem klEuler_secondMoment_le {κ K0 L ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1)
    (hL : 0 ≤ L)
    (h0 : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := Channel.posterior prior s z)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤ L)
    (h1 : Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := klPosterior prior s z (Channel.posteriorMean prior s z) vp 1)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤ L)
    (hKL : klPhiEntropy prior s z (Channel.posteriorMean prior s z) vp 1 ≤ ε)
    (hs1 : (vp - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    (hs2 : (vp - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0) ≤ forwardMomentsExp κ / 4)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := klPosterior prior s z (Channel.posteriorMean prior s z) vp θ)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤
      Real.exp ε * (L + (vp - 1) ^ 2 / 2 *
        (Real.exp 1 * (4 * (forwardMomentsConst κ * K0) / forwardMomentsExp κ) ^ 2 +
          (8 / forwardMomentsExp κ) ^ 2)) := by
  set mS := Channel.posteriorMean prior s z with hmS
  set μ := Channel.posterior prior s z with hμ
  set c := forwardMomentsExp κ with hcdef
  set C := forwardMomentsConst κ with hCdef
  set B := C * K0 with hBdef
  have hc : 0 < c := forwardMomentsExp_pos hκ
  have hcκ : c ≤ κ := forwardMomentsExp_le κ hκ
  have hC1 : 1 ≤ C := one_le_forwardMomentsConst κ
  have hB0 : 0 ≤ B := mul_nonneg (by linarith) hK0
  have hKB : K0 ≤ B := by rw [hBdef]; nlinarith
  set γ := klGamma vp θ with hγdef
  have hγ0 : 0 ≤ γ := klGamma_nonneg hvp1 hθ0 hθ1
  have hγle : γ ≤ (vp - 1) ^ 2 / 2 := klGamma_le hvp1 hθ0 hθ1
  have hγc : γ ≤ c / 2 := hγle.trans hs1
  have hγB : γ * B ≤ c / 4 := (mul_le_mul_of_nonneg_right hγle hB0).trans hs2
  -- exponential moments under ν₀ and ν₁
  have hΘm := measurable_channelExpMomentStatistic (prior := prior) s z
  have hΘ0 := fun y => channelExpMomentStatistic_nonneg (prior := prior) s z y
  have hIμ : Integrable (fun y => Real.exp (c * channelExpMomentStatistic prior s z y)) μ := by
    refine hm.1.mono' ((measurable_const.mul hΘm).exp.aestronglyMeasurable) ?_
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcκ (hΘ0 y))
  have hBμ : ∫ y, Real.exp (c * channelExpMomentStatistic prior s z y) ∂μ ≤ Real.exp B := by
    refine (integral_mono hIμ hm.1 (fun y => ?_)).trans (hm.2.trans (Real.exp_le_exp.mpr hKB))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcκ (hΘ0 y))
  have hτ0 : 0 ≤ Real.log vp := Real.log_nonneg hvp1
  have hτ : Real.log vp ≤ forwardMomentsTauStar κ := by
    unfold forwardMomentsTauStar
    exact Real.log_le_log (by linarith) hvp2
  obtain ⟨-, -, hI1, hB1⟩ := forwardPosteriorMoments prior s (Real.log vp) z 0 hκ hK0 hm hτ0 hτ
  have hpt : Tests.cachedEulerPoint z mS vp = channelEulerPoint prior s (Real.log vp) z 0 := by
    unfold Tests.cachedEulerPoint channelEulerPoint
    rw [Real.exp_log (by linarith)]
    simp [hmS]
  have hν1eq : klPosterior prior s z mS vp 1 =
      Channel.posterior prior (s + Real.log vp) (channelEulerPoint prior s (Real.log vp) z 0) := by
    rw [klPosterior_one prior hvp1, hpt]
  rw [← hν1eq] at hI1 hB1
  rw [norm_zero] at hB1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hB1
  -- the measure ν₁ as a weighted measure
  have hweight1 : klPosterior prior s z mS vp 1 = positiveWeightMeasure μ (klDensity prior s z mS vp 1) :=
    klPosterior_eq_weight prior hvp1 zero_le_one mS
  have hprob1 : IsProbabilityMeasure (klPosterior prior s z mS vp 1) :=
    isProbabilityMeasure_klPosterior prior 1
  have hprobW : IsProbabilityMeasure (positiveWeightMeasure μ (klDensity prior s z mS vp 1)) := by
    rw [← hweight1]; exact hprob1
  -- tail estimates
  have hUm : Measurable (Tests.cachedSignal s mS) := by
    unfold Tests.cachedSignal; fun_prop
  have hVm : Measurable (fun y => ‖Tests.cachedSignal s mS y‖ ^ 2) := hUm.norm.pow_const 2
  have hHm := measurable_klH s z mS
  have htailμ := tail_abstract (ν := μ) hΘm hHm hVm hΘ0 (klH_exact_abs_le prior)
    (fun y => by positivity) (fluctuation_sq_le_exact prior) hc hγ0 hγc hB0 hγB hIμ hBμ
  have htailν := tail_abstract (ν := klPosterior prior s z mS vp 1) hΘm hHm hVm hΘ0
    (klH_exact_abs_le prior) (fun y => by positivity) (fluctuation_sq_le_exact prior)
    hc hγ0 hγc hB0 hγB hI1 hB1
  -- L² membership
  have hU2μ : MemLp (Tests.cachedSignal s mS) 2 μ := by
    simpa using Tests.memLp_cachedSignal prior s s z mS 2
  have hU2ν : MemLp (Tests.cachedSignal s mS) 2 (positiveWeightMeasure μ (klDensity prior s z mS vp 1)) := by
    rw [← hweight1]
    unfold klPosterior
    simpa using Tests.memLp_cachedSignal prior s _ _ mS 2
  -- the density bound
  have hKL1 : 0 ≤ klPhiEntropy prior s z mS vp 1 := klEntropy_nonneg prior _
  set κ0 := Real.exp (θ * klPhiEntropy prior s z mS vp 1) with hκ0def
  have hκ0 : 0 ≤ κ0 := (Real.exp_pos _).le
  have hdle : ∀ y, klDensity prior s z mS vp θ y ≤
      κ0 * ((1 - θ) + θ * klDensity prior s z mS vp 1 y) * (1 + |Real.exp (γ * klH s z mS y) - 1|) := by
    intro y
    have h := klDensity_le_mixture prior (s := s) (z := z) hvp1 hθ0 hθ1 y
    rw [← klDensity_one prior hvp1 mS y] at h
    refine h.trans ?_
    have hmix : 0 ≤ (1 - θ) + θ * klDensity prior s z mS vp 1 y := by
      have := klDensity_nonneg prior s z mS vp 1 y
      nlinarith
    have hE : Real.exp (γ * klH s z mS y) ≤ 1 + |Real.exp (γ * klH s z mS y) - 1| := by
      have := le_abs_self (Real.exp (γ * klH s z mS y) - 1)
      linarith
    exact mul_le_mul_of_nonneg_left hE (mul_nonneg hκ0 hmix)
  have hmain := sqrt_frobeniusSq_dominated_le (μ := μ) hUm (d1 := klDensity prior s z mS vp 1)
    (d := klDensity prior s z mS vp θ) (w := fun y => |Real.exp (γ * klH s z mS y) - 1|)
    (measurable_klDensity prior s z mS vp 1) (klDensity_nonneg prior s z mS vp 1)
    (measurable_klDensity prior s z mS vp θ)
    (by
      have h1 : Measurable (fun y => Real.exp (γ * klH s z mS y) - 1) :=
        (Real.measurable_exp.comp (hHm.const_mul γ)).sub_const 1
      exact continuous_abs.measurable.comp h1)
    (fun y => abs_nonneg _) hU2μ hU2ν (θ := θ) (κ0 := κ0)
    (L := L) (G := γ * (Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2)) hθ0 hθ1 hκ0
    (klDensity_nonneg prior s z mS vp θ) hdle htailμ.1 (by rw [← hweight1]; exact htailν.1)
    htailμ.2 (by rw [← hweight1]; exact htailν.2) h0 (by rw [← hweight1]; exact h1)
  -- identify the weighted moment with the posterior moment
  have hid : realWeightedSecondMoment μ (klDensity prior s z mS vp θ) (Tests.cachedSignal s mS) =
      secondMomentMatrix (μ := klPosterior prior s z mS vp θ) (Tests.cachedSignal s mS) := by
    rw [realWeightedSecondMoment_eq_secondMomentMatrix _ _ (measurable_klDensity prior s z mS vp θ)
      (Filter.Eventually.of_forall (klDensity_nonneg prior s z mS vp θ)),
      ← klPosterior_eq_weight prior hvp1 hθ0 mS]
  rw [hid] at hmain
  refine hmain.trans ?_
  have hκ0le : κ0 ≤ Real.exp ε := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_right hθ1 hKL1]
  have hTc : 0 ≤ Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2 := by positivity
  have hG : γ * (Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2) ≤
      (vp - 1) ^ 2 / 2 * (Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2) :=
    mul_le_mul_of_nonneg_right hγle hTc
  calc κ0 * (L + γ * (Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2))
      ≤ Real.exp ε * (L + (vp - 1) ^ 2 / 2 * (Real.exp 1 * (4 * B / c) ^ 2 + (8 / c) ^ 2)) :=
        mul_le_mul hκ0le (by linarith) (by positivity) (Real.exp_pos _).le


/-- The common-center second moment (`Tests.testedSecondMomentMatrix`) at the real Euler point with
parameter `θ` is the second moment of `ν_θ` of the cached signal `W = e^s y - m_s(z)`. -/
theorem testedSecondMoment_klScale_eq (hvp : 1 ≤ vp) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tests.testedSecondMomentMatrix prior s (klScale vp θ) z
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale vp θ)) =
      secondMomentMatrix (μ := klPosterior prior s z (Channel.posteriorMean prior s z) vp θ)
        (Tests.cachedSignal s (Channel.posteriorMean prior s z)) := by
  have hv : 0 < klScale vp θ := by linarith [one_le_klScale hvp hθ]
  rw [Tests.testedSecondMomentMatrix_eq_secondMomentMatrix prior s _ hv]
  rfl

/-- **`lem:kl-euler-moments`.** Exact Euler trajectory (cache `m_s(z)`), starting moment bound
`PosteriorExpMoment prior s z κ K₀`.  If the common-center second moments at the starting point `(s,z)`
and at the look-ahead point `(s + log v_+, z + (v_+-1)m_s(z))` have Frobenius norm at most `L`, and
the forward KL is at most `ε`, then every real Euler point has common-center second moment of Frobenius
norm at most `e^ε (L + γ̄T)` and forward KL at most `ε + γ̄ C K₀ / c`, where `γ̄ = (v_+-1)²/2`,
`c = forwardMomentsExp κ`, `C = forwardMomentsConst κ`, `B = C K₀` and
`T = e (4B/c)² + (8/c)²`; the explicit smallness conditions are `γ̄ ≤ c/2` and `γ̄ B ≤ c/4`. -/
theorem kl_euler_moments {κ K0 L ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1)
    (hL : 0 ≤ L)
    (h0 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s 1 z z)) ≤ L)
    (h1 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s vp z
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) vp))) ≤ L)
    (hKL : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log vp)
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) vp))).toReal ≤ ε)
    (hs1 : (vp - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    (hs2 : (vp - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0) ≤ forwardMomentsExp κ / 4)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (klScale vp θ) z
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale vp θ)))) ≤
      Real.exp ε * (L + (vp - 1) ^ 2 / 2 *
        (Real.exp 1 * (4 * (forwardMomentsConst κ * K0) / forwardMomentsExp κ) ^ 2 +
          (8 / forwardMomentsExp κ) ^ 2)) ∧
    (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log (klScale vp θ))
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale vp θ)))).toReal ≤
      ε + (vp - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0 / forwardMomentsExp κ) := by
  set mS := Channel.posteriorMean prior s z with hmS
  have hφ1 : klPhiEntropy prior s z mS vp 1 = (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log vp) (Tests.cachedEulerPoint z mS vp))).toReal := by
    unfold klPhiEntropy
    rw [klPosterior_one prior hvp1]
  have h0' : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := Channel.posterior prior s z)
      (Tests.cachedSignal s mS))) ≤ L := by
    have := testedSecondMoment_klScale_eq prior (s := s) (z := z) hvp1 (le_refl (0 : ℝ))
    rw [klScale_zero] at this
    simp only [Tests.cachedEulerPoint, sub_self, zero_smul, add_zero] at this
    rw [klPosterior_zero] at this
    rw [← this]
    simpa [Tests.cachedEulerPoint] using h0
  have h1' : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := klPosterior prior s z mS vp 1)
      (Tests.cachedSignal s mS))) ≤ L := by
    have := testedSecondMoment_klScale_eq prior (s := s) (z := z) hvp1 (zero_le_one' ℝ)
    rw [klScale_one hvp1] at this
    rw [← this]
    exact h1
  have hKL' : klPhiEntropy prior s z mS vp 1 ≤ ε := by rw [hφ1]; exact hKL
  refine ⟨?_, ?_⟩
  · rw [testedSecondMoment_klScale_eq prior hvp1 hθ0]
    exact klEuler_secondMoment_le prior hκ hK0 hm hvp1 hvp2 hL h0' h1' hKL' hs1 hs2 hθ0 hθ1
  · have hint := klEntropy_le_interior prior (s := s) (z := z) (mhat := mS) hvp1 hθ0 hθ1
    have hk := klK_abs_le (prior := prior) (s := s) (z := z) (mhat := mS) (vp := vp) (d1 := 0)
      hκ hK0 hm (by simp [hmS]) hvp1 hvp2 hθ0 hθ1
    have hγ0 := klGamma_nonneg hvp1 hθ0 hθ1
    have hγ1 := klGamma_le hvp1 hθ0 hθ1
    have hφ1nn : 0 ≤ klPhiEntropy prior s z mS vp 1 := klEntropy_nonneg prior _
    have hθφ : θ * klPhiEntropy prior s z mS vp 1 ≤ klPhiEntropy prior s z mS vp 1 :=
      mul_le_of_le_one_left hφ1nn hθ1
    simp only [add_zero, zero_div] at hk
    have hkk : klGamma vp θ * klK prior s z mS vp θ ≤
        (vp - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0 / forwardMomentsExp κ) := by
      calc klGamma vp θ * klK prior s z mS vp θ
          ≤ klGamma vp θ * (forwardMomentsConst κ * K0 / forwardMomentsExp κ) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) hγ0
        _ ≤ _ := mul_le_mul_of_nonneg_right hγ1 (by
            have := forwardMomentsExp_pos hκ
            have := (forwardMomentsConst_pos κ).le
            positivity)
    have hφθ : klPhiEntropy prior s z mS vp θ = (klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + Real.log (klScale vp θ))
          (Tests.cachedEulerPoint z mS (klScale vp θ)))).toReal := rfl
    rw [← hφθ]
    linarith

end Assembly

end SqrtDiffusion.Posterior
