import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSound

/-!
# `lem:kl-euler-moments`, multiplicative form: second moments at the intermediate Euler points

`docs/implementation/T5-v3-euler-mult.md`.  `Posterior.kl_euler_moments` (`DyadicKLEulerMoments`) bounds the second moment at the intermediate Euler
points by the *additive* `e^ε (L + γ̄ T)`, `T ≍ K₀²`.  The manuscript (`lem:kl-euler-moments`, proof via `lem:weighted-second-moment`) states the multiplicative
`≤ C L` under `h²(𝔡₁ + log₊(1/L)) ≪ 1`.  Here the multiplicative form is proved by a truncation of the weight `e^{γΘ}` at the level `Θ = R`:

* on `{Θ ≤ R}` the weight is at most `e^{γR}` (a constant, hence `e^{γR} L` for the second moment);
* on `{Θ > R}` the weight `e^{γΘ}` is dominated by `(4/c) e^{-cR/4} e^{cΘ}` (`tail_trunc_abstract`), so the second moment is at most `(4/c) e^{B - cR/4}`;
* `R = R*(L) = (4/c) max{0, B + log(4/(cL))}` makes the tail at most `L`.

The reduction to `sqrt_frobeniusSq_dominated_le` (unchanged) rescales `κ₀ ↦ κ₀ e^{γR}` and the tail bound `G ↦ G/e^{γR}`.

* `tail_trunc_abstract`: the truncated tail estimate;
* `klEuler_secondMoment_le_mult_R`: the second moment `≤ e^ε (e^{γ̄R} L + (4/c) e^{B - cR/4})` for every `R ≥ 0`;
* `klEuler_secondMoment_le_mult`: `≤ e^ε (e^{γ̄ R*} L + L)`, `0 < L`;
* `klEulerFamily_of_tests_mult`: the form with the tests' statistics (`klEulerFamily_of_tests`).
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

/-! ### The truncated tail estimate -/

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- **Truncated tail estimate.** For a probability measure with `E e^{cΘ} ≤ e^B`, `0 ≤ V ≤ Θ` and `0 ≤ γ ≤ c/2`, the tail of the weight `e^{γΘ}` beyond the level `R` satisfies
`E[1_{Θ>R} e^{γΘ} V] ≤ (4/c) e^{B - cR/4}`. -/
theorem tail_trunc_abstract {Θ V : Ω → ℝ} (hΘm : Measurable Θ) (hVm : Measurable V)
    (hΘ0 : ∀ y, 0 ≤ Θ y) (hV0 : ∀ y, 0 ≤ V y) (hVΘ : ∀ y, V y ≤ Θ y)
    {c B γ R : ℝ} (hc : 0 < c) (hγc : γ ≤ c / 2)
    (hI : Integrable (fun y => Real.exp (c * Θ y)) ν)
    (hmom : ∫ y, Real.exp (c * Θ y) ∂ν ≤ Real.exp B) :
    Integrable (fun y => (if R < Θ y then Real.exp (γ * Θ y) else 0) * V y) ν ∧
      ∫ y, (if R < Θ y then Real.exp (γ * Θ y) else 0) * V y ∂ν ≤ 4 / c * Real.exp (B - c * R / 4) := by
  have hpt : ∀ y, (if R < Θ y then Real.exp (γ * Θ y) else 0) * V y ≤
      4 / c * Real.exp (-(c * R / 4)) * Real.exp (c * Θ y) := by
    intro y
    by_cases hy : R < Θ y
    · simp only [hy, ↓reduceIte]
      have h1 : V y ≤ 4 / c * Real.exp (c / 4 * Θ y) := by
        have h := Real.add_one_le_exp (c / 4 * Θ y)
        have h2 : Θ y ≤ 4 / c * (c / 4 * Θ y + 1) := by
          have : 4 / c * (c / 4 * Θ y + 1) = Θ y + 4 / c := by field_simp
          rw [this]
          have : 0 ≤ 4 / c := by positivity
          linarith
        calc V y ≤ Θ y := hVΘ y
          _ ≤ 4 / c * (c / 4 * Θ y + 1) := h2
          _ ≤ 4 / c * Real.exp (c / 4 * Θ y) :=
            mul_le_mul_of_nonneg_left h (by positivity)
      have h2 : Real.exp (γ * Θ y) ≤ Real.exp (c / 2 * Θ y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hγc (hΘ0 y))
      have h3 : Real.exp (3 * c / 4 * Θ y) ≤ Real.exp (-(c * R / 4)) * Real.exp (c * Θ y) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      calc Real.exp (γ * Θ y) * V y
          ≤ Real.exp (c / 2 * Θ y) * (4 / c * Real.exp (c / 4 * Θ y)) :=
            mul_le_mul h2 h1 (hV0 y) (Real.exp_nonneg _)
        _ = 4 / c * Real.exp (3 * c / 4 * Θ y) := by
            have : Real.exp (c / 2 * Θ y) * Real.exp (c / 4 * Θ y) = Real.exp (3 * c / 4 * Θ y) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (c / 2 * Θ y) * (4 / c * Real.exp (c / 4 * Θ y))
                = 4 / c * (Real.exp (c / 2 * Θ y) * Real.exp (c / 4 * Θ y)) := by ring
              _ = _ := by rw [this]
        _ ≤ 4 / c * (Real.exp (-(c * R / 4)) * Real.exp (c * Θ y)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 / c * Real.exp (-(c * R / 4)) * Real.exp (c * Θ y) := by ring
    · simp only [hy, ↓reduceIte, zero_mul]
      positivity
  have hmeas : Measurable (fun y => (if R < Θ y then Real.exp (γ * Θ y) else 0) * V y) := by
    refine Measurable.mul (Measurable.ite (measurableSet_lt measurable_const hΘm)
      (Real.measurable_exp.comp (hΘm.const_mul γ)) measurable_const) hVm
  have hnn : ∀ y, 0 ≤ (if R < Θ y then Real.exp (γ * Θ y) else 0) * V y := by
    intro y
    refine mul_nonneg ?_ (hV0 y)
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hint : Integrable (fun y => 4 / c * Real.exp (-(c * R / 4)) * Real.exp (c * Θ y)) ν :=
    hI.const_mul _
  refine ⟨hint.mono' hmeas.aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [] with y
    rw [Real.norm_of_nonneg (hnn y)]
    exact hpt y
  · calc ∫ y, (if R < Θ y then Real.exp (γ * Θ y) else 0) * V y ∂ν
        ≤ ∫ y, 4 / c * Real.exp (-(c * R / 4)) * Real.exp (c * Θ y) ∂ν :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hint
            (Filter.Eventually.of_forall hpt)
      _ = 4 / c * Real.exp (-(c * R / 4)) * ∫ y, Real.exp (c * Θ y) ∂ν := integral_const_mul _ _
      _ ≤ 4 / c * Real.exp (-(c * R / 4)) * Real.exp B :=
          mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = 4 / c * Real.exp (B - c * R / 4) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end Tail

/-! ### The second moment along the Euler family -/

section Assembly

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {s : ℝ} {z : EuclideanSpace ℝ ι} {vp : ℝ}

/-- **`lem:kl-euler-moments`, multiplicative form** (second moments, raw form, truncation level `R ≥ 0`).  The hypotheses are those of `klEuler_secondMoment_le` without `hs2`
(only `γ̄ = (v_+-1)²/2 ≤ c/2`).  The second moment of `ν_θ` of the cached signal is at most
`e^ε (e^{γ̄R} L + (4/c) e^{B - cR/4})`, `c = forwardMomentsExp κ`, `B = forwardMomentsConst κ · K₀`. -/
theorem klEuler_secondMoment_le_mult_R {κ K0 L ε R : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (h0 : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := Channel.posterior prior s z)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤ L)
    (h1 : Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := klPosterior prior s z (Channel.posteriorMean prior s z) vp 1)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤ L)
    (hKL : klPhiEntropy prior s z (Channel.posteriorMean prior s z) vp 1 ≤ ε)
    (hs1 : (vp - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := klPosterior prior s z (Channel.posteriorMean prior s z) vp θ)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤
      Real.exp ε * (Real.exp ((vp - 1) ^ 2 / 2 * R) * L +
        4 / forwardMomentsExp κ *
          Real.exp (forwardMomentsConst κ * K0 - forwardMomentsExp κ * R / 4)) := by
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
  -- truncated tail estimates
  have hUm : Measurable (Tests.cachedSignal s mS) := by
    unfold Tests.cachedSignal; fun_prop
  have hVm : Measurable (fun y => ‖Tests.cachedSignal s mS y‖ ^ 2) := hUm.norm.pow_const 2
  have hHm := measurable_klH s z mS
  have htailμ := tail_trunc_abstract (ν := μ) (R := R) (B := B) (γ := γ) hΘm hVm hΘ0
    (fun y => by positivity) (fluctuation_sq_le_exact prior) hc hγc hIμ hBμ
  have htailν := tail_trunc_abstract (ν := klPosterior prior s z mS vp 1) (R := R) (B := B) (γ := γ)
    hΘm hVm hΘ0 (fun y => by positivity) (fluctuation_sq_le_exact prior) hc hγc hI1 hB1
  -- rescaling by C1 = e^{γR}
  set C1 := Real.exp (γ * R) with hC1def
  have hC1pos : 0 < C1 := Real.exp_pos _
  have hC11 : 1 ≤ C1 := Real.one_le_exp (mul_nonneg hγ0 hR)
  set G0 := 4 / c * Real.exp (B - c * R / 4) with hG0def
  set wr : EuclideanSpace ℝ ι → ℝ := fun y =>
    if R < channelExpMomentStatistic prior s z y then
      Real.exp (γ * channelExpMomentStatistic prior s z y) else 0 with hwrdef
  have hwr0 : ∀ y, 0 ≤ wr y := by
    intro y; simp only [hwrdef]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hwrm : Measurable wr :=
    Measurable.ite (measurableSet_lt measurable_const hΘm)
      (Real.measurable_exp.comp (hΘm.const_mul γ)) measurable_const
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
      (κ0 * C1) * ((1 - θ) + θ * klDensity prior s z mS vp 1 y) * (1 + wr y / C1) := by
    intro y
    have h := klDensity_le_mixture prior (s := s) (z := z) hvp1 hθ0 hθ1 y
    rw [← klDensity_one prior hvp1 mS y] at h
    refine h.trans ?_
    have hmix : 0 ≤ (1 - θ) + θ * klDensity prior s z mS vp 1 y := by
      have := klDensity_nonneg prior s z mS vp 1 y
      nlinarith
    have hE : Real.exp (γ * klH s z mS y) ≤ C1 + wr y := by
      have hHΘ := klH_exact_abs_le prior (s := s) (z := z) y
      have h2 : Real.exp (γ * klH s z mS y) ≤ Real.exp (γ * channelExpMomentStatistic prior s z y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hHΘ) hγ0)
      by_cases hy : R < channelExpMomentStatistic prior s z y
      · have : wr y = Real.exp (γ * channelExpMomentStatistic prior s z y) := by
          simp only [hwrdef, hy, ↓reduceIte]
        rw [this] at *
        linarith
      · have hy' : channelExpMomentStatistic prior s z y ≤ R := not_lt.mp hy
        have h3 : Real.exp (γ * channelExpMomentStatistic prior s z y) ≤ C1 :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy' hγ0)
        have := hwr0 y
        linarith
    have hE' : Real.exp (γ * klH s z mS y) ≤ C1 * (1 + wr y / C1) := by
      have : C1 * (1 + wr y / C1) = C1 + wr y := by field_simp
      rw [this]; exact hE
    calc κ0 * ((1 - θ) + θ * klDensity prior s z mS vp 1 y) * Real.exp (γ * klH s z mS y)
        ≤ κ0 * ((1 - θ) + θ * klDensity prior s z mS vp 1 y) * (C1 * (1 + wr y / C1)) :=
          mul_le_mul_of_nonneg_left hE' (mul_nonneg hκ0 hmix)
      _ = (κ0 * C1) * ((1 - θ) + θ * klDensity prior s z mS vp 1 y) * (1 + wr y / C1) := by ring
  have hwdiv_meas : Measurable (fun y => wr y / C1) := hwrm.div_const C1
  have hgμ : Integrable (fun y => wr y / C1 * ‖Tests.cachedSignal s mS y‖ ^ 2) μ := by
    refine (htailμ.1.div_const C1).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hwrdef]; ring
  have hgν : Integrable (fun y => wr y / C1 * ‖Tests.cachedSignal s mS y‖ ^ 2)
      (positiveWeightMeasure μ (klDensity prior s z mS vp 1)) := by
    rw [← hweight1]
    refine (htailν.1.div_const C1).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hwrdef]; ring
  have hGμ : ∫ y, wr y / C1 * ‖Tests.cachedSignal s mS y‖ ^ 2 ∂μ ≤ G0 / C1 := by
    have : ∫ y, wr y / C1 * ‖Tests.cachedSignal s mS y‖ ^ 2 ∂μ =
        (∫ y, wr y * ‖Tests.cachedSignal s mS y‖ ^ 2 ∂μ) / C1 := by
      rw [← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only; ring
    rw [this]
    exact div_le_div_of_nonneg_right htailμ.2 hC1pos.le
  have hGν : ∫ y, wr y / C1 * ‖Tests.cachedSignal s mS y‖ ^ 2
      ∂(positiveWeightMeasure μ (klDensity prior s z mS vp 1)) ≤ G0 / C1 := by
    rw [← hweight1]
    have : ∫ y, wr y / C1 * ‖Tests.cachedSignal s mS y‖ ^ 2 ∂(klPosterior prior s z mS vp 1) =
        (∫ y, wr y * ‖Tests.cachedSignal s mS y‖ ^ 2 ∂(klPosterior prior s z mS vp 1)) / C1 := by
      rw [← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only; ring
    rw [this]
    exact div_le_div_of_nonneg_right htailν.2 hC1pos.le
  have hmain := sqrt_frobeniusSq_dominated_le (μ := μ) hUm (d1 := klDensity prior s z mS vp 1)
    (d := klDensity prior s z mS vp θ) (w := fun y => wr y / C1)
    (measurable_klDensity prior s z mS vp 1) (klDensity_nonneg prior s z mS vp 1)
    (measurable_klDensity prior s z mS vp θ) hwdiv_meas
    (fun y => div_nonneg (hwr0 y) hC1pos.le) hU2μ hU2ν (θ := θ) (κ0 := κ0 * C1)
    (L := L) (G := G0 / C1) hθ0 hθ1 (mul_nonneg hκ0 hC1pos.le)
    (klDensity_nonneg prior s z mS vp θ) hdle hgμ hgν hGμ hGν h0 (by rw [← hweight1]; exact h1)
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
  have hG0nn : 0 ≤ G0 := by positivity
  have hC1le : C1 ≤ Real.exp ((vp - 1) ^ 2 / 2 * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hγle hR)
  have hval : κ0 * C1 * (L + G0 / C1) = κ0 * (C1 * L + G0) := by
    field_simp
  rw [hval]
  have h2 : C1 * L + G0 ≤ Real.exp ((vp - 1) ^ 2 / 2 * R) * L + G0 := by
    nlinarith [mul_le_mul_of_nonneg_right hC1le hL]
  calc κ0 * (C1 * L + G0) ≤ Real.exp ε * (C1 * L + G0) :=
        mul_le_mul_of_nonneg_right hκ0le (by positivity)
    _ ≤ Real.exp ε * (Real.exp ((vp - 1) ^ 2 / 2 * R) * L + G0) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-- The truncation level `R*(L) = (4/c) max{0, B + log(4/(cL))}`, `c = forwardMomentsExp κ`, `B = forwardMomentsConst κ · K₀`. -/
def klEulerRstar (κ K0 L : ℝ) : ℝ :=
  4 / forwardMomentsExp κ *
    max 0 (forwardMomentsConst κ * K0 + Real.log (4 / (forwardMomentsExp κ * L)))

theorem klEulerRstar_nonneg {κ : ℝ} (hκ : 0 < κ) (K0 L : ℝ) : 0 ≤ klEulerRstar κ K0 L := by
  have := forwardMomentsExp_pos hκ
  unfold klEulerRstar
  positivity

/-- The tail at the level `R*(L)` is at most `L`. -/
theorem klEulerRstar_tail_le {κ : ℝ} (hκ : 0 < κ) (K0 : ℝ) {L : ℝ} (hL : 0 < L) :
    4 / forwardMomentsExp κ *
      Real.exp (forwardMomentsConst κ * K0 - forwardMomentsExp κ * klEulerRstar κ K0 L / 4) ≤ L := by
  have hc : 0 < forwardMomentsExp κ := forwardMomentsExp_pos hκ
  set c := forwardMomentsExp κ
  set B := forwardMomentsConst κ * K0
  set M := max 0 (B + Real.log (4 / (c * L))) with hM
  have hcR : c * klEulerRstar κ K0 L / 4 = M := by
    have hc' : forwardMomentsExp κ ≠ 0 := hc.ne'
    unfold klEulerRstar
    rw [hM]
    show forwardMomentsExp κ * (4 / forwardMomentsExp κ *
      max 0 (forwardMomentsConst κ * K0 + Real.log (4 / (forwardMomentsExp κ * L)))) / 4 =
      max 0 (forwardMomentsConst κ * K0 + Real.log (4 / (forwardMomentsExp κ * L)))
    field_simp
  rw [hcR]
  have hMge : B + Real.log (4 / (c * L)) ≤ M := le_max_right _ _
  have hlog : Real.exp (-Real.log (4 / (c * L))) = c * L / 4 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have : Real.exp (B - M) ≤ c * L / 4 := by
    rw [← hlog]
    exact Real.exp_le_exp.mpr (by linarith)
  calc 4 / c * Real.exp (B - M) ≤ 4 / c * (c * L / 4) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = L := by field_simp

/-- The multiplicative bound of `lem:kl-euler-moments`: `e^ε (e^{γ̄ R*(L)} L + L)`, `γ̄ = (v_+-1)²/2`. -/
def klEulerMultBound (κ K0 vp L ε : ℝ) : ℝ :=
  Real.exp ε * (Real.exp ((vp - 1) ^ 2 / 2 * klEulerRstar κ K0 L) * L + L)

/-- **`lem:kl-euler-moments`, multiplicative form** (second moments, raw form): for `0 < L`, the second moment of `ν_θ` of the cached signal is at most
`klEulerMultBound κ K₀ v_+ L ε = e^ε (e^{γ̄ R*} L + L)`; `R* = (4/c) max{0, B + log(4/(cL))}` is `≲ (K₀ + log₊(1/L))`, so the bound is `≲ L` as soon as
`γ̄ (K₀ + log₊(1/L)) ≲ 1`. -/
theorem klEuler_secondMoment_le_mult {κ K0 L ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1)
    (hL : 0 < L)
    (h0 : Real.sqrt (frobeniusSq (secondMomentMatrix (μ := Channel.posterior prior s z)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤ L)
    (h1 : Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := klPosterior prior s z (Channel.posteriorMean prior s z) vp 1)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤ L)
    (hKL : klPhiEntropy prior s z (Channel.posteriorMean prior s z) vp 1 ≤ ε)
    (hs1 : (vp - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (frobeniusSq (secondMomentMatrix
      (μ := klPosterior prior s z (Channel.posteriorMean prior s z) vp θ)
      (Tests.cachedSignal s (Channel.posteriorMean prior s z)))) ≤ klEulerMultBound κ K0 vp L ε := by
  have h := klEuler_secondMoment_le_mult_R prior hκ hK0 hm hvp1 hvp2 hL.le (klEulerRstar_nonneg hκ K0 L)
    h0 h1 hKL hs1 hθ0 hθ1
  refine h.trans ?_
  unfold klEulerMultBound
  exact mul_le_mul_of_nonneg_left (by linarith [klEulerRstar_tail_le hκ K0 hL]) (Real.exp_pos _).le

/-- **`lem:kl-euler-moments`, multiplicative form**, with the tested second moments (`Tests.testedSecondMomentMatrix`), as `kl_euler_moments`. -/
theorem kl_euler_moments_mult {κ K0 L ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1)
    (hL : 0 < L)
    (h0 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s 1 z z)) ≤ L)
    (h1 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s vp z
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) vp))) ≤ L)
    (hKL : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log vp)
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) vp))).toReal ≤ ε)
    (hs1 : (vp - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (klScale vp θ) z
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale vp θ)))) ≤
      klEulerMultBound κ K0 vp L ε := by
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
  rw [testedSecondMoment_klScale_eq prior hvp1 hθ0]
  exact klEuler_secondMoment_le_mult prior hκ hK0 hm hvp1 hvp2 hL h0' h1' hKL' hs1 hθ0 hθ1

end Assembly

end SqrtDiffusion.Posterior
