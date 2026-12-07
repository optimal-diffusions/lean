import SqrtDiffusion.Tests.ApproxMoment.Decision
import SqrtDiffusion.Tests.ApproxMoment.EqualTime
import SqrtDiffusion.Posterior.DirectComputedCacheHull
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.Parameters.CoarseTrajectoryScalarBase

/-!
# Direct route, certificate transfer: accepted tests give `PositiveTrajectoryTested` (plan item 6)

Manuscript: `main_upper_v2_sections/predictor_approximate_scores.tex`, proof of
`prop:predictor-certificate` (i) and `lem:propagation`, "New tests and certificates"
(`eq:approximate-derived-equal-time`), with `lem:approximate-moment-test`.

All statements are **deterministic**.  The inputs are the conclusions of the executed tests, as they
are produced outside the exceptional events by `Tests.approxMom_gaussian_guarantee`,
`Tests.approxMomStart_gaussian_guarantee` and `RetainedComparison.approxAsm_mixedTime_accepted`:

* the starting second-moment (covariance) test accepted: `|C_s(z)|_F ≤ 3κL_h` and the cache error
  `|m̂^cache − m_s(z)| ≤ E_c`;
* the second-moment tests at the computed Euler look-ahead point `x_E = z + (e^{3h}−1) m̂^cache` and at the
  `2J²` computed auxiliary points `x_E ± C_* h J² ρ^r c_{j,r}` accepted: `|A_{u,x}|_F ≤ 11κL_h`;
* the mixed-time test accepted: `J(ν_{s,z}, ν_{s+3h,x_E}) ≤ j₀`.

The output is `Posterior.PositiveTrajectoryTested` for the **exact** posteriors at the computed auxiliary
points `directComputedAuxPoint`, in the form consumed by `Posterior/DirectComputedCache*` and
`Posterior/DirectComputedHull/*`.  Nothing is derived about probabilities of the exceptional events.

* `dirCert_kl_aux_le`: KL from the starting posterior to an auxiliary posterior (three-point identity
  `eq:starting-point-kl`, KL at the Euler point from the mixed-time certificate, reverse-free equal-time
  certificate `eq:approximate-derived-equal-time`, mean offset from the cache error).
* `dirCert_positiveTested_of_accepted`: the generic transfer.
* `dirCert_positiveTested_of_scale`: the specialization to `CoarseTrajectoryScale`
  (`12L`, `16 𝔡₁`, `coarseTrajectoryQ`, `coarseTrajectoryDelta`).
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The displacement `± C_* h J² ρ^r c_{j,r}` of the auxiliary point of index `k` from the computed Euler
look-ahead point (`eq:approximate-auxiliary-points`). -/
def dirCertAuxShift (J : ℕ) (h Cstar ρ : ℝ) (d : Fin J → Fin J → E) (k : HullIndex J) : E :=
  (hullAuxSign k.2 * (((J * J : ℕ) : ℝ) * (h * Cstar * ρ ^ (k.1.2 : ℕ)))) • d k.1.1 k.1.2

/-- The computed auxiliary point is the computed Euler look-ahead point plus its displacement. -/
theorem directComputedAuxPoint_eq_euler_add (J : ℕ) (h Cstar ρ : ℝ) (z cache : E)
    (d : Fin J → Fin J → E) (k : HullIndex J) :
    directComputedAuxPoint J h Cstar ρ z cache d k =
      Tests.cachedEulerPoint z cache (Real.exp (3 * h)) + dirCertAuxShift J h Cstar ρ d k := by
  unfold directComputedAuxPoint Tests.cachedEulerPoint dirCertAuxShift
  abel

/-- The displacement of a computed auxiliary point from the exact-score Euler point
`z + (e^{3h}-1) m_s(z)`: the cache error contribution plus the auxiliary displacement. -/
theorem dirCert_aux_displacement (s : ℝ) (J : ℕ) (h Cstar ρ : ℝ) (z cache : E)
    (d : Fin J → Fin J → E) (k : HullIndex J) :
    channelPosteriorPairDisplacement prior s (s + 3 * h) z
        (directComputedAuxPoint J h Cstar ρ z cache d k) =
      (Real.exp (3 * h) - 1) • (cache - Channel.posteriorMean prior s z) +
        dirCertAuxShift J h Cstar ρ d k := by
  rw [directComputedAuxPoint_displacement prior J s h Cstar ρ z cache d k,
    hullAuxPoint_displacement prior J s h Cstar ρ z d k]
  unfold dirCertAuxShift
  rw [add_comm]

theorem dirCert_aux_displacement_le (s : ℝ) (J : ℕ) (h Cstar ρ : ℝ) (z cache : E)
    (d : Fin J → Fin J → E) (k : HullIndex J) (hh : 0 ≤ h) (Ec r : ℝ)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hshift : ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r) :
    ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z
        (directComputedAuxPoint J h Cstar ρ z cache d k)‖ ≤
      (Real.exp (3 * h) - 1) * Ec + r := by
  rw [dirCert_aux_displacement prior s J h Cstar ρ z cache d k]
  refine (norm_add_le _ _).trans ?_
  have he : 0 ≤ Real.exp (3 * h) - 1 := by
    have := Real.one_le_exp (by linarith : 0 ≤ 3 * h)
    linarith
  rw [norm_smul, Real.norm_of_nonneg he]
  gcongr

/-- The mean offset used in the three-point identity differs from the second-moment offset by the cache
error. -/
theorem dirCert_testedMeanOffset_norm_le (s v : ℝ) (z cache x : E) (Ec : ℝ)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    ‖Tests.testedMeanOffset prior s v z x‖ ≤ ‖Tests.approxMomOffset prior s v cache x‖ + Ec := by
  have h : Tests.testedMeanOffset prior s v z x =
      Tests.approxMomOffset prior s v cache x + (cache - Channel.posteriorMean prior s z) := by
    unfold Tests.testedMeanOffset Tests.approxMomOffset
    abel
  rw [h]
  exact (norm_add_le _ _).trans (by linarith)

/-- **KL from the starting posterior to a computed auxiliary posterior.**  From the Jeffreys bound `j₀` at the
computed Euler point `x_E` (mixed-time certificate), the second-moment certificates `|A|_F ≤ B` at `x_E` and
at `x_E + Δ`, and the cache error `E_c`:
`KL(ν_{s,z} ‖ ν_{s+log v,x_E+Δ}) ≤ j₀ + 4|Δ|√B + 2|Δ|(√B + E_c)` (`1 ≤ v ≤ 2`).  The equal-time Jeffreys
certificate is derived (`eq:approximate-derived-equal-time`), not tested. -/
theorem dirCert_kl_aux_le (s v : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (z cache xE Δ : E)
    (j0 B Ec : ℝ)
    (hmix : (jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) xE)).toReal ≤ j0)
    (hE : Tests.approxMomTarget prior s v cache xE ≤ B)
    (hA : Tests.approxMomTarget prior s v cache (xE + Δ) ≤ B)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) (xE + Δ))).toReal ≤
      j0 + 4 * ‖Δ‖ * Real.sqrt B + 2 * ‖Δ‖ * (Real.sqrt B + Ec) := by
  have hv : 0 < v := by linarith
  rw [Tests.toReal_klDiv_start_auxiliary prior s v hv z xE Δ]
  -- KL at the Euler point
  have hSB : jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) xE) ≠ ⊤ :=
    (jeffreysDiv_ne_top_iff _ _).mpr ⟨klDiv_posterior_pair_ne_top prior _ _ _ _,
      klDiv_posterior_pair_ne_top prior _ _ _ _⟩
  have hKL0 : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) xE)).toReal ≤ j0 :=
    (ENNReal.toReal_mono hSB (klDiv_le_jeffreysDiv _ _)).trans hmix
  -- equal-time KL
  have hBA : jeffreysDiv (Channel.posterior prior (s + Real.log v) xE)
      (Channel.posterior prior (s + Real.log v) (xE + Δ)) ≠ ⊤ :=
    (jeffreysDiv_ne_top_iff _ _).mpr ⟨klDiv_posterior_pair_ne_top prior _ _ _ _,
      klDiv_posterior_pair_ne_top prior _ _ _ _⟩
  have hJ := Tests.approxMom_equalTime_jeffreys_le prior s v hvlo hvhi cache xE Δ B hE hA
  have hKL1 : (klDiv (Channel.posterior prior (s + Real.log v) xE)
      (Channel.posterior prior (s + Real.log v) (xE + Δ))).toReal ≤ 4 * ‖Δ‖ * Real.sqrt B := by
    refine le_trans ?_ hJ
    rw [jeffreysDiv_comm (Channel.posterior prior (s + Real.log v) (xE + Δ))]
    exact ENNReal.toReal_mono hBA (klDiv_le_jeffreysDiv _ _)
  -- cross term
  have hζ := Tests.approxMom_offset_le_sqrt_target prior s v cache xE B hE
  have hoff := dirCert_testedMeanOffset_norm_le prior s v z cache xE Ec hcache
  have hbd : ‖Tests.testedMeanOffset prior s v z xE‖ ≤ Real.sqrt B + Ec := by linarith
  have hinner := (le_abs_self _).trans (abs_real_inner_le_norm Δ (Tests.testedMeanOffset prior s v z xE))
  have hprod := mul_le_mul_of_nonneg_left hbd (norm_nonneg Δ)
  have hsize : 0 ≤ ‖Δ‖ * (Real.sqrt B + Ec) :=
    mul_nonneg (norm_nonneg _) (by
      have := norm_nonneg (Tests.testedMeanOffset prior s v z xE)
      linarith)
  have hcross : v * ⟪Δ, Tests.testedMeanOffset prior s v z xE⟫ ≤ 2 * ‖Δ‖ * (Real.sqrt B + Ec) := by
    have h1 := mul_le_mul_of_nonneg_left (hinner.trans hprod) hv.le
    have h2 := mul_le_mul_of_nonneg_right hvhi hsize
    nlinarith only [h1, h2]
  linarith only [hKL0, hKL1, hcross]


theorem hullIndex_card' (J : ℕ) : Fintype.card (HullIndex J) = 2 * J ^ 2 := by
  simp only [HullIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The `3h ≤ log 2` hypothesis gives `1 ≤ e^{3h} ≤ 2`. -/
theorem dirCert_scale_bounds {h : ℝ} (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) :
    1 ≤ Real.exp (3 * h) ∧ Real.exp (3 * h) ≤ 2 :=
  ⟨Real.one_le_exp (by linarith),
    (Real.exp_le_exp.mpr h3).trans_eq (Real.exp_log (by norm_num))⟩

/-- **Certificate transfer for the direct construction (deterministic).**

Consider a coarse local step from the starting point `(s, z)` with computed cache `ĉ = cache`, computed
Euler look-ahead point `x_E = z + (e^{3h} − 1) ĉ`, and computed auxiliary points
`x_k = directComputedAuxPoint … = x_E + dirCertAuxShift … k` (`k ∈ HullIndex J`, `2J²` points).
Suppose the executed tests accepted, with the soundness conclusions

* starting second-moment test: `|C_s(z)|_F ≤ 3κL_h` (`hstart`) and the cache error `|ĉ − m_s(z)| ≤ E_c`
  (`hcache`);
* second-moment tests at `x_E` and at every `x_k`: `|A|_F ≤ 11κL_h` (`hEulerA`, `hAuxA`);
* mixed-time test: `J(ν_{s,z}, ν_{s+3h,x_E}) ≤ j₀` (`hmixed`);

and suppose the exponential moment bounds hold for the exact posteriors at `(s,z)` and `(s+3h, x_k)`
(the exceptional events of localization), the auxiliary displacements are at most `r` (`hshift`), and the
arithmetic margins hold.  Then the exact posteriors at the computed points satisfy
`PositiveTrajectoryTested`, the hypothesis of `Posterior/DirectComputedCache*`.

Arithmetic margins: `44κL_h ≤ L_c` (covariance), `(e^{3h}−1)E_c + r ≤ δ` (displacement),
`j₀ + 6r√(11κL_h) + 2rE_c ≤ rate` (KL of one auxiliary posterior, Lemma `dirCert_kl_aux_le`),
`2J²·rate ≤ Q ≤ trajKLThreshold` (sum over the `2J²` auxiliary points). -/
theorem dirCert_positiveTested_of_accepted
    {J : ℕ} (s h Cstar ρ : ℝ) (z cache : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (κ Lh Ec j0 r Lc D Q δ rate : ℝ)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    -- conclusions of the accepted tests
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * Lh))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ 11 * (κ * Lh))
    (hAuxA : ∀ k : HullIndex J, Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (directComputedAuxPoint J h Cstar ρ z cache d k) ≤ 11 * (κ * Lh))
    (hmixed : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ j0)
    -- exponential moment bounds of the exact posteriors
    (hexp_start : PosteriorExpMoment prior s z (1 / 32) D)
    (hexp_tested : ∀ k : HullIndex J, PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint J h Cstar ρ z cache d k) (1 / 32) D)
    -- geometry of the auxiliary points
    (hshift : ∀ k : HullIndex J, ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r) (hr : 0 ≤ r)
    -- arithmetic margins
    (hLc : 0 < Lc) (hcov : 44 * (κ * Lh) ≤ Lc) (hD : 1 ≤ D)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ trajKLThreshold) (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ δ)
    (hrate : j0 + 6 * r * Real.sqrt (11 * (κ * Lh)) + 2 * r * Ec ≤ rate)
    (hsum : 2 * (J : ℝ) ^ 2 * rate ≤ Q) :
    PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z cache d) Lc D Q δ := by
  obtain ⟨hv1, hv2⟩ := dirCert_scale_bounds hh h3
  have hEc : 0 ≤ Ec := (norm_nonneg _).trans hcache
  have hlogv : s + Real.log (Real.exp (3 * h)) = s + 3 * h := by rw [Real.log_exp]
  have hsqrt_nn : 0 ≤ Real.sqrt (11 * (κ * Lh)) := Real.sqrt_nonneg _
  have hdel : 0 ≤ δ := by
    refine le_trans ?_ hδ
    have : 0 ≤ Real.exp (3 * h) - 1 := by linarith
    positivity
  have hklk : ∀ k : HullIndex J, klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (hullTestedTime s h k)
        (directComputedAuxPoint J h Cstar ρ z cache d k)) ≤ ENNReal.ofReal rate := by
    intro k
    have hpt := directComputedAuxPoint_eq_euler_add J h Cstar ρ z cache d k
    have hk := dirCert_kl_aux_le prior s (Real.exp (3 * h)) hv1 hv2 z cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) (dirCertAuxShift J h Cstar ρ d k)
      j0 (11 * (κ * Lh)) Ec (by rw [hlogv]; exact hmixed) hEulerA (by rw [← hpt]; exact hAuxA k)
      hcache
    rw [hlogv, ← hpt] at hk
    have hΔ := hshift k
    have hsq := hsqrt_nn
    have hb : j0 + 4 * ‖dirCertAuxShift J h Cstar ρ d k‖ * Real.sqrt (11 * (κ * Lh)) +
        2 * ‖dirCertAuxShift J h Cstar ρ d k‖ * (Real.sqrt (11 * (κ * Lh)) + Ec) ≤ rate := by
      have h1 := mul_le_mul_of_nonneg_right hΔ hsq
      have h2 := mul_le_mul_of_nonneg_right hΔ (by linarith : 0 ≤ Real.sqrt (11 * (κ * Lh)) + Ec)
      nlinarith only [h1, h2, hrate]
    show klDiv _ (Channel.posterior prior (s + 3 * h) _) ≤ _
    rw [← ENNReal.ofReal_toReal (klDiv_posterior_pair_ne_top prior s (s + 3 * h) z _)]
    exact ENNReal.ofReal_le_ofReal (hk.trans hb)
  refine
    { scale_pos := hLc
      one_le_D := hD
      Q_nonneg := hQ0
      Q_small := hQ
      delta_nonneg := hdel
      time_ge := fun i => by show s ≤ s + 3 * h; linarith
      cov_start := hstart.trans (by linarith)
      cov_tested := fun k => ?_
      exp_start := hexp_start
      exp_tested := hexp_tested
      scale := fun k => ?_
      disp := fun k => ?_
      kl := ?_ }
  · have hc := (Tests.approxMom_certificates_of_soundness prior s (Real.exp (3 * h)) κ Lh hv1 hv2
      cache _ (hAuxA k)).2.2
    rw [hlogv] at hc
    exact hc.trans hcov
  · show Real.exp (s + 3 * h - s) ≤ 2
    rwa [show s + 3 * h - s = 3 * h by ring]
  · exact (dirCert_aux_displacement_le prior s J h Cstar ρ z cache d k hh Ec r hcache (hshift k)).trans hδ
  · calc _ ≤ ∑ _k : HullIndex J, ENNReal.ofReal rate := Finset.sum_le_sum (fun k _ => hklk k)
      _ = ENNReal.ofReal (2 * (J : ℝ) ^ 2 * rate) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hullIndex_card']
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        · simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
          rw [ENNReal.ofReal_mul (by positivity)]
          simp
      _ ≤ ENNReal.ofReal Q := ENNReal.ofReal_le_ofReal hsum


/-- **The transfer at the scale of the direct construction.**  With `p : CoarseTrajectoryScale J b 𝔡₁ h L C_*`
(`L = L_h`), a test constant `κ ≤ 3/11` and the four auxiliary quantities `E_c`, `j₀`, `r`, the exact
posteriors at the computed auxiliary points satisfy exactly the hypothesis consumed by
`Posterior/DirectComputedCache*` and `Posterior/DirectComputedHull/*`:
`PositiveTrajectoryTested … (12 L) (16 𝔡₁) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L C_*)`.
Margins: `(e^{3h}−1)E_c + r ≤ coarseTrajectoryDelta`, and `j₀ + 6r√(11κL) + 2rE_c ≤ 4/b`. -/
theorem dirCert_positiveTested_of_scale
    {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (s ρ : ℝ) (z cache : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (κ Ec j0 r : ℝ) (h3 : 3 * h ≤ Real.log 2) (hκ : κ ≤ 3 / 11)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hAuxA : ∀ k : HullIndex J, Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (directComputedAuxPoint J h Cstar ρ z cache d k) ≤ 11 * (κ * L))
    (hmixed : (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ j0)
    (hexp_start : PosteriorExpMoment prior s z (1 / 32) (16 * d1))
    (hexp_tested : ∀ k : HullIndex J, PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint J h Cstar ρ z cache d k) (1 / 32) (16 * d1))
    (hshift : ∀ k : HullIndex J, ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r) (hr : 0 ≤ r)
    (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ coarseTrajectoryDelta J b h L Cstar)
    (hrate : j0 + 6 * r * Real.sqrt (11 * (κ * L)) + 2 * r * Ec ≤ 4 / b) :
    PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z cache d) (12 * L) (16 * d1)
      (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar) := by
  have hL := p.tolerance_pos
  have hb := p.b_pos
  have hsum : 2 * (J : ℝ) ^ 2 * (4 / b) ≤ coarseTrajectoryQ J b := by
    have hj := mul_le_mul_of_nonneg_right p.J_real (sq_nonneg (J : ℝ))
    unfold coarseTrajectoryQ
    calc _ = 8 * (J : ℝ) ^ 2 / b := by ring
      _ ≤ 16 * (J : ℝ) ^ 3 / b := div_le_div_of_nonneg_right (by nlinarith) hb.le
  refine dirCert_positiveTested_of_accepted prior s h Cstar ρ z cache d κ L Ec j0 r (12 * L)
    (16 * d1) _ _ (4 / b) p.step_pos.le h3 hstart hcache hEulerA hAuxA hmixed hexp_start
    hexp_tested hshift hr (by positivity) (by nlinarith) (by linarith [p.intrinsic])
    p.Q_pos.le p.Q_le_threshold hδ hrate hsum

end SqrtDiffusion.Algorithm.DirectApprox
