import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertTransfer
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertShift
import SqrtDiffusion.Posterior.ForwardMoments
import SqrtDiffusion.Posterior.DyadicKLTransfer

/-!
# `main_upper_v3` with the forward KL program: certificate transfer, computed tested points to `PositiveTrajectoryTested`

Retarget of `DirApproxCertTransfer.lean` / `DirApproxCertShift.lean` (plan in `docs/implementation/T5-v3-kl-chain.md`, Section 1.1).

Manuscript (`main_upper_v3_sections`): `lem:propagation` ("Moments before a pending test", "New tests and certificates"),
`lem:forward-kl-transfer` (`eq:forward-kl-transfer`), `lem:forward-posterior-moments`, `lem:shift`.

All statements are **deterministic**.  The inputs are the conclusions of the executed tests:

* the second moment tests at the Euler look-ahead point and at the `2J²` computed auxiliary points accepted: `|A_{u,x}|_F ≤ 11κL_h`;
* the forward KL certificate at the Euler look-ahead point: `KL(ν_{s,z} ‖ ν_{s+3h,Z^E(u₊)}) ≤ k₀`
  (v2: a Jeffreys bound from the mixed-time test);
* the cache accuracy `|m̂_s^cache − m_s(z)| ≤ E_c` (the raw score error; in v2 the starting test).

The exponential moments are at a **free exponent `θ`**: the forward moments (`forwardMoments_nominal`) are at
`forwardMomentsExp κ₀`, which is below `1/32` for every admissible `κ₀`; `PositiveTrajectoryTested` is hard-wired at `1/32`.
`PositiveTrajectoryTestedExp` is the same record with the exponent as a parameter, and `PositiveTrajectoryTestedExp.toTested`
converts back exactly when `1/32 ≤ θ`.

* `dirKL_kl_aux_le`: forward KL from the starting posterior to an auxiliary posterior (`lem:forward-kl-transfer`).
* `dirKL_positiveTested_of_accepted`, `dirKL_positiveTested_of_scale`: the transfer.
* `dirKL_nominal_moments`: moment and anchor accuracy at any point with pair displacement `≤ 1` from the starting moment.
* `dirKL_tested_shift`: transfer to the exact-score counterparts, exact-point moments supplied (no exponent loss).
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### `PositiveTrajectoryTested` with a free exponent -/

/-- `PositiveTrajectoryTested` with the exponent `θ` of the exponential moment bounds as a parameter
(the fields are those of `PositiveTrajectoryTested`; there `θ = 1/32`). -/
structure PositiveTrajectoryTestedExp (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (θ : ℝ) (s : ℝ) (z : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)
    (L D Q δ : ℝ) : Prop where
  scale_pos : 0 < L
  one_le_D : 1 ≤ D
  Q_nonneg : 0 ≤ Q
  Q_small : Q ≤ trajKLThreshold
  delta_nonneg : 0 ≤ δ
  time_ge : ∀ i, s ≤ u i
  cov_start : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L
  cov_tested : ∀ i, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (u i) (x i))) ≤ L
  exp_start : PosteriorExpMoment prior s z θ D
  exp_tested : ∀ i, PosteriorExpMoment prior (u i) (x i) θ D
  scale : ∀ i, Real.exp (u i - s) ≤ 2
  disp : ∀ i, ‖channelPosteriorPairDisplacement prior s (u i) z (x i)‖ ≤ δ
  kl : ∑ i, InformationTheory.klDiv (Channel.posterior prior s z)
    (Channel.posterior prior (u i) (x i)) ≤ ENNReal.ofReal Q

section Conversions

variable {prior : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure prior] {θ : ℝ} {s : ℝ}
  {z : EuclideanSpace ℝ ι} {u : κ → ℝ} {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}

/-- `PositiveTrajectoryTested` is the case `θ = 1/32`. -/
theorem PositiveTrajectoryTested.toExp (h : PositiveTrajectoryTested prior s z u x L D Q δ) :
    PositiveTrajectoryTestedExp prior (1 / 32) s z u x L D Q δ :=
  { scale_pos := h.scale_pos, one_le_D := h.one_le_D, Q_nonneg := h.Q_nonneg, Q_small := h.Q_small
    delta_nonneg := h.delta_nonneg, time_ge := h.time_ge, cov_start := h.cov_start
    cov_tested := h.cov_tested, exp_start := h.exp_start, exp_tested := h.exp_tested
    scale := h.scale, disp := h.disp, kl := h.kl }

/-- **The conversion back.**  A record at an exponent `θ ≥ 1/32` is a `PositiveTrajectoryTested`
(`PosteriorExpMoment` weakens to a smaller exponent). -/
theorem PositiveTrajectoryTestedExp.toTested (h : PositiveTrajectoryTestedExp prior θ s z u x L D Q δ)
    (hθ : 1 / 32 ≤ θ) : PositiveTrajectoryTested prior s z u x L D Q δ :=
  { scale_pos := h.scale_pos, one_le_D := h.one_le_D, Q_nonneg := h.Q_nonneg, Q_small := h.Q_small
    delta_nonneg := h.delta_nonneg, time_ge := h.time_ge, cov_start := h.cov_start
    cov_tested := h.cov_tested, exp_start := h.exp_start.mono hθ
    exp_tested := fun i => (h.exp_tested i).mono hθ
    scale := h.scale, disp := h.disp, kl := h.kl }

/-- Weakening the exponent. -/
theorem PositiveTrajectoryTestedExp.mono (h : PositiveTrajectoryTestedExp prior θ s z u x L D Q δ)
    {θ' : ℝ} (hθ : θ' ≤ θ) : PositiveTrajectoryTestedExp prior θ' s z u x L D Q δ :=
  { h with exp_start := h.exp_start.mono hθ, exp_tested := fun i => (h.exp_tested i).mono hθ }

end Conversions

/-! ### KL from the starting posterior to an auxiliary posterior -/

section KLAux

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Forward KL from the starting posterior to a computed auxiliary posterior** (`lem:forward-kl-transfer`,
`eq:starting-point-kl`).  From the forward KL certificate `KL(ν_{s,z} ‖ ν_{s+log v,x_E}) ≤ k₀` at the Euler point,
the second moment certificates `|A|_F ≤ B` at `x_E` and `x_E + Δ`, and the cache error `E_c`:
`KL(ν_{s,z} ‖ ν_{s+log v,x_E+Δ}) ≤ k₀ + 4|Δ|√B + 2|Δ|(√B + E_c)` (`1 ≤ v ≤ 2`).  The equal-time Jeffreys bound
`J(ν_aux, ν_E) ≤ 4|Δ|√B` is derived from the second moment certificates (`approxMom_equalTime_jeffreys_le`). -/
theorem dirKL_kl_aux_le (s v : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (z cache xE Δ : EuclideanSpace ℝ ι)
    (k0 B Ec : ℝ)
    (hKL : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) xE)).toReal ≤ k0)
    (hE : Tests.approxMomTarget prior s v cache xE ≤ B)
    (hA : Tests.approxMomTarget prior s v cache (xE + Δ) ≤ B)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) (xE + Δ))).toReal ≤
      k0 + 4 * ‖Δ‖ * Real.sqrt B + 2 * ‖Δ‖ * (Real.sqrt B + Ec) := by
  have hv : 0 < v := by linarith
  rw [Tests.toReal_klDiv_start_auxiliary prior s v hv z xE Δ]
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
  linarith only [hKL, hKL1, hcross]

/-- **`lem:forward-kl-transfer` in terms of the posterior means** (`eq:forward-kl-transfer`): for a same-time displacement
`Δ`, `KL(ν_{s,z} ‖ ν_{u,x+Δ}) ≤ KL(ν_{s,z} ‖ ν_{u,x}) + Δ·(m_u(x+Δ) − e^{u−s} m_s(z))`
(`Posterior.forwardKL_transfer_le`, with `v E_P Y = m_P`). -/
theorem dirKL_forwardKL_transfer_mean (s u : ℝ) (z x Δ : EuclideanSpace ℝ ι) :
    (klDiv (Channel.posterior prior s z) (Channel.posterior prior u (x + Δ))).toReal ≤
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior u x)).toReal +
        ⟪Δ, Channel.posteriorMean prior u (x + Δ) -
          Real.exp (u - s) • Channel.posteriorMean prior s z⟫ := by
  refine (forwardKL_transfer_le prior s u z x Δ).trans ?_
  have hm := posteriorMean_eq_exp_smul_signalMean prior s u (x + Δ)
  have hs := posteriorSignalMean_start prior s z
  have : Real.exp (u - s) * ⟪Δ, posteriorSignalMean prior s u (x + Δ) - posteriorSignalMean prior s s z⟫ =
      ⟪Δ, Channel.posteriorMean prior u (x + Δ) - Real.exp (u - s) • Channel.posteriorMean prior s z⟫ := by
    rw [← inner_smul_right, smul_sub, ← hm, hs]
  rw [this]

/-- **Auxiliary forward KL through the manuscript form of `lem:forward-kl-transfer`**: the mean offset bound
`|m_u(x+Δ) − v m_s(z)| ≤ 2(√B + E_c)` (`dirCert_mean_offset_le`) gives
`KL(ν_{s,z} ‖ ν_{s+log v,x_E+Δ}) ≤ k₀ + 2|Δ|(√B + E_c)`, with no equal-time term. -/
theorem dirKL_kl_aux_le' (s v : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (z cache xE Δ : EuclideanSpace ℝ ι)
    (k0 B Ec : ℝ)
    (hKL : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) xE)).toReal ≤ k0)
    (hA : Tests.approxMomTarget prior s v cache (xE + Δ) ≤ B)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log v) (xE + Δ))).toReal ≤
      k0 + 2 * ‖Δ‖ * (Real.sqrt B + Ec) := by
  have hv : 0 < v := by linarith
  have h1 := dirKL_forwardKL_transfer_mean prior s (s + Real.log v) z xE Δ
  rw [show s + Real.log v - s = Real.log v by ring, Real.exp_log hv] at h1
  have hmean := dirCert_mean_offset_le prior s v hvlo hvhi z cache (xE + Δ) B Ec hA hcache
  have hin := (le_abs_self _).trans (abs_real_inner_le_norm Δ
    (Channel.posteriorMean prior (s + Real.log v) (xE + Δ) - v • Channel.posteriorMean prior s z))
  have hprod := mul_le_mul_of_nonneg_left hmean (norm_nonneg Δ)
  linarith only [h1, hKL, hin, hprod]

end KLAux

/-! ### The transfer -/

section Transfer

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Certificate transfer for the direct construction with the forward KL certificate (deterministic).**

Consider a coarse local step from the starting point `(s, z)` with computed cache `m̂ = cache`, computed Euler look-ahead
point `x_E = z + (e^{3h} − 1) m̂`, and computed auxiliary points `x_k = x_E + dirCertAuxShift … k` (`k ∈ HullIndex J`,
`2J²` points).  Suppose the executed tests accepted with their soundness conclusions

* cache accuracy `|m̂ − m_s(z)| ≤ E_c` and starting covariance `|C_s(z)|_F ≤ 3κL_h`;
* second moment tests at `x_E` and at every `x_k`: `|A|_F ≤ 11κL_h`;
* forward KL test: `KL(ν_{s,z} ‖ ν_{s+3h,x_E}) ≤ k₀`;

and suppose the exponential moment bounds (exponent `θ`) hold at `(s, z)` and at `(s+3h, x_k)` (supplied by
`dirKL_nominal_moments`), the auxiliary displacements are at most `r`, and the arithmetic margins hold.  Then the exact
posteriors at the computed points satisfy `PositiveTrajectoryTestedExp θ`.

Margins: `44κL_h ≤ L_c`, `(e^{3h} − 1)E_c + r ≤ δ`, `k₀ + 6r√(11κL_h) + 2rE_c ≤ rate`, `2J²·rate ≤ Q ≤ trajKLThreshold`. -/
theorem dirKL_positiveTested_of_accepted
    {J : ℕ} (θ s h Cstar ρ : ℝ) (z cache : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (κ Lh Ec k0 r Lc D Q δ rate : ℝ)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * Lh))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ 11 * (κ * Lh))
    (hAuxA : ∀ k : HullIndex J, Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (directComputedAuxPoint J h Cstar ρ z cache d k) ≤ 11 * (κ * Lh))
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ k0)
    (hexp_start : PosteriorExpMoment prior s z θ D)
    (hexp_tested : ∀ k : HullIndex J, PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint J h Cstar ρ z cache d k) θ D)
    (hshift : ∀ k : HullIndex J, ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r) (hr : 0 ≤ r)
    (hLc : 0 < Lc) (hcov : 44 * (κ * Lh) ≤ Lc) (hD : 1 ≤ D)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ trajKLThreshold) (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ δ)
    (hrate : k0 + 6 * r * Real.sqrt (11 * (κ * Lh)) + 2 * r * Ec ≤ rate)
    (hsum : 2 * (J : ℝ) ^ 2 * rate ≤ Q) :
    PositiveTrajectoryTestedExp prior θ s z (hullTestedTime s h)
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
    have hk := dirKL_kl_aux_le prior s (Real.exp (3 * h)) hv1 hv2 z cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) (dirCertAuxShift J h Cstar ρ d k)
      k0 (11 * (κ * Lh)) Ec (by rw [hlogv]; exact hKL) hEulerA (by rw [← hpt]; exact hAuxA k)
      hcache
    rw [hlogv, ← hpt] at hk
    have hΔ := hshift k
    have hsq := hsqrt_nn
    have hb : k0 + 4 * ‖dirCertAuxShift J h Cstar ρ d k‖ * Real.sqrt (11 * (κ * Lh)) +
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
(`L = L_h`), `κ ≤ 3/11`, and the quantities `E_c`, `k₀` (forward KL at the Euler point), `r`:
`PositiveTrajectoryTestedExp θ … (12 L) (16 𝔡₁) (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L C_*)`.
Margins: `(e^{3h}−1)E_c + r ≤ coarseTrajectoryDelta`, `k₀ + 6r√(11κL) + 2rE_c ≤ 4/b`. -/
theorem dirKL_positiveTested_of_scale
    {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (θ s ρ : ℝ) (z cache : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (κ Ec k0 r : ℝ) (h3 : 3 * h ≤ Real.log 2) (hκ : κ ≤ 3 / 11)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hAuxA : ∀ k : HullIndex J, Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (directComputedAuxPoint J h Cstar ρ z cache d k) ≤ 11 * (κ * L))
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ k0)
    (hexp_start : PosteriorExpMoment prior s z θ (16 * d1))
    (hexp_tested : ∀ k : HullIndex J, PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint J h Cstar ρ z cache d k) θ (16 * d1))
    (hshift : ∀ k : HullIndex J, ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r) (hr : 0 ≤ r)
    (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ coarseTrajectoryDelta J b h L Cstar)
    (hrate : k0 + 6 * r * Real.sqrt (11 * (κ * L)) + 2 * r * Ec ≤ 4 / b) :
    PositiveTrajectoryTestedExp prior θ s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z cache d) (12 * L) (16 * d1)
      (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar) := by
  have hL := p.tolerance_pos
  have hb := p.b_pos
  have hsum : 2 * (J : ℝ) ^ 2 * (4 / b) ≤ coarseTrajectoryQ J b := by
    have hj := mul_le_mul_of_nonneg_right p.J_real (sq_nonneg (J : ℝ))
    unfold coarseTrajectoryQ
    calc _ = 8 * (J : ℝ) ^ 2 / b := by ring
      _ ≤ 16 * (J : ℝ) ^ 3 / b := div_le_div_of_nonneg_right (by nlinarith) hb.le
  exact dirKL_positiveTested_of_accepted prior θ s h Cstar ρ z cache d κ L Ec k0 r (12 * L)
    (16 * d1) _ _ (4 / b) p.step_pos.le h3 hstart hcache hEulerA hAuxA hKL hexp_start
    hexp_tested hshift hr (by positivity) (by nlinarith) (by linarith [p.intrinsic])
    p.Q_pos.le p.Q_le_threshold hδ hrate hsum

/-- The same at the exponent `1/32` of `PositiveTrajectoryTested`, or any `θ ≥ 1/32`. -/
theorem dirKL_positiveTested_of_scale_tested
    {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
    (θ s ρ : ℝ) (hθ : 1 / 32 ≤ θ) (z cache : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (κ Ec k0 r : ℝ) (h3 : 3 * h ≤ Real.log 2) (hκ : κ ≤ 3 / 11)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hAuxA : ∀ k : HullIndex J, Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (directComputedAuxPoint J h Cstar ρ z cache d k) ≤ 11 * (κ * L))
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ k0)
    (hexp_start : PosteriorExpMoment prior s z θ (16 * d1))
    (hexp_tested : ∀ k : HullIndex J, PosteriorExpMoment prior (s + 3 * h)
      (directComputedAuxPoint J h Cstar ρ z cache d k) θ (16 * d1))
    (hshift : ∀ k : HullIndex J, ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r) (hr : 0 ≤ r)
    (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ coarseTrajectoryDelta J b h L Cstar)
    (hrate : k0 + 6 * r * Real.sqrt (11 * (κ * L)) + 2 * r * Ec ≤ 4 / b) :
    PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z cache d) (12 * L) (16 * d1)
      (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar) :=
  (dirKL_positiveTested_of_scale prior p θ s ρ z cache d κ Ec k0 r h3 hκ hstart hcache hEulerA hAuxA hKL
    hexp_start hexp_tested hshift hr hδ hrate).toTested hθ

end Transfer

/-! ### Moments at the computed nominal points from the starting moment -/

section Moments

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The Euler point of the pair displacement is the point itself. -/
theorem dirKL_channelEulerPoint_pairDisplacement (s u : ℝ) (z x : EuclideanSpace ℝ ι) :
    channelEulerPoint prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x) = x := by
  unfold channelEulerPoint channelPosteriorPairDisplacement
  abel

/-- **Moments before a pending test** (`lem:propagation`, `lem:forward-posterior-moments`).  From the exponential moment
`(κ₀, K₀)` at the starting point alone: at every point `x` at a time `u ∈ [s, s+3h]` with pair displacement
`|x − z − (e^{u−s}−1)m_s(z)| ≤ 1`, the exponential moment bound holds at the exponent `forwardMomentsExp κ₀` and level
`C(A+1)𝔡₁`, and the mean is within `C√((A+1)𝔡₁) + 2E_c` of the rescaled cache `e^{u−s} m̂`. -/
theorem dirKL_nominal_moments (s u h : ℝ) (z x cache : EuclideanSpace ℝ ι) {κ0 K0 A d1 Ec : ℝ}
    (hκ : 0 < κ0) (hd1 : 1 ≤ d1) (hK0 : 0 ≤ K0) (hKA : K0 ≤ A * d1)
    (hm : PosteriorExpMoment prior s z κ0 K0) (hu0 : s ≤ u) (huh : u ≤ s + 3 * h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ0)
    (hΔ : ‖channelPosteriorPairDisplacement prior s u z x‖ ≤ 1)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    PosteriorExpMoment prior u x (forwardMomentsExp κ0) (forwardMomentsConst κ0 * (A + 1) * d1) ∧
      ‖Channel.posteriorMean prior u x - Real.exp (u - s) • cache‖ ≤
        forwardMomentsConst κ0 * Real.sqrt ((A + 1) * d1) + 2 * Ec := by
  have hpt := dirKL_channelEulerPoint_pairDisplacement prior s u z x
  have := forwardMoments_nominal prior s (u - s) h z (channelPosteriorPairDisplacement prior s u z x) cache
    (κ := κ0) (K₀ := K0) (A := A) (d₁ := d1) (E := Ec) hκ hd1 hK0 hKA hm (by linarith) (by linarith) h3 hΔ
    hcache
  rw [hpt, show s + (u - s) = u by ring] at this
  exact this

/-- The moment and the anchor accuracy at a computed auxiliary point (displacement `(e^{3h}−1)E_c + r ≤ 1`). -/
theorem dirKL_aux_nominal_moments (s h Cstar ρ : ℝ) {J : ℕ} (z cache : EuclideanSpace ℝ ι)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (k : HullIndex J) (hh : 0 ≤ h)
    {κ0 K0 A d1 Ec r : ℝ} (hκ : 0 < κ0) (hd1 : 1 ≤ d1) (hK0 : 0 ≤ K0) (hKA : K0 ≤ A * d1)
    (hm : PosteriorExpMoment prior s z κ0 K0) (h3 : 3 * h ≤ forwardMomentsTauStar κ0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hshift : ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r) (hdelta : (Real.exp (3 * h) - 1) * Ec + r ≤ 1) :
    PosteriorExpMoment prior (s + 3 * h) (directComputedAuxPoint J h Cstar ρ z cache d k)
      (forwardMomentsExp κ0) (forwardMomentsConst κ0 * (A + 1) * d1) ∧
    ‖Channel.posteriorMean prior (s + 3 * h) (directComputedAuxPoint J h Cstar ρ z cache d k) -
      Real.exp (3 * h) • cache‖ ≤ forwardMomentsConst κ0 * Real.sqrt ((A + 1) * d1) + 2 * Ec := by
  have hdisp := dirCert_aux_displacement_le prior s J h Cstar ρ z cache d k hh Ec r hcache hshift
  have := dirKL_nominal_moments prior s (s + 3 * h) h z (directComputedAuxPoint J h Cstar ρ z cache d k)
    cache hκ hd1 hK0 hKA hm (by linarith) le_rfl h3
    (hdisp.trans hdelta) hcache
  simpa [show s + 3 * h - s = 3 * h by ring] using this

end Moments

/-! ### The exact-score counterparts -/

section Shift

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Transfer of `PositiveTrajectoryTestedExp` from the computed points `x` to the exact-score counterparts `y`**
(`lem:shift`(a),(b), version for `main_upper_v3`).  As `PositiveTrajectoryTested.shift`, with one difference: the
exponential moment at the exact points is *supplied* (`hexp_y`: `lem:forward-posterior-moments` applies at the exact
counterpart `y_i` with `|y_i − z − (e^{u_i−s}−1)m_s(z)| ≤ 1`, so there is no exponent loss `c ↦ c/6`).  The covariance bound
and the signed KL shift still come from the shift hypotheses at `x_i` towards `y_i`
(`Tests.SpatialShiftConditions`, built by `dirCert_spatialShift_of_accepted` from the accepted covariance and a moment at
`x_i`).  Constants: `L' ≥ max(L, 3L_g)`, `D' ≥ D`, `δ' ≥ δ + r`, `Q' ≥ Q + |κ|(rM + 3L_g r²)`. -/
theorem dirKL_tested_shift {θ s : ℝ} {z : EuclideanSpace ℝ ι} {u : κ → ℝ}
    {x : κ → EuclideanSpace ℝ ι} {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTestedExp prior θ s z u x L D Q δ)
    (y : κ → EuclideanSpace ℝ ι) (c K R Lg r M : ℝ)
    (hshift : ∀ i, Tests.SpatialShiftConditions prior (u i) c K R Lg (x i) (y i - x i))
    (hr : ∀ i, ‖y i - x i‖ ≤ r) (hr0 : 0 ≤ r) (hM : 0 ≤ M) (hLg0 : 0 ≤ Lg)
    (hmean : ∀ i, ‖Channel.posteriorMean prior (u i) (x i) -
      Real.exp (u i - s) • Channel.posteriorMean prior s z‖ ≤ M)
    (L' D' Q' δ' : ℝ)
    (hL : L ≤ L') (hL3 : 3 * Lg ≤ L') (hD : D ≤ D')
    (hexp_y : ∀ i, PosteriorExpMoment prior (u i) (y i) θ D')
    (hδ : δ + r ≤ δ') (hQ : Q + (Fintype.card κ : ℝ) * (r * M + 3 * Lg * r ^ 2) ≤ Q')
    (hQ' : Q' ≤ trajKLThreshold) :
    PositiveTrajectoryTestedExp prior θ s z u y L' D' Q' δ' := by
  have hctrl := fun i => dirCert_shift_control prior (u i) c K R Lg (x i) (y i) (hshift i)
  have hfin_y : ∀ i, klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (y i)) ≠ ⊤ :=
    fun i => klDiv_posterior_pair_ne_top prior s (u i) z (y i)
  have hfin_x : ∀ i, klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i)) ≠ ⊤ :=
    fun i => klDiv_posterior_pair_ne_top prior s (u i) z (x i)
  have hterm : ∀ i, (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (y i))).toReal ≤
      (klDiv (Channel.posterior prior s z) (Channel.posterior prior (u i) (x i))).toReal +
        (r * M + 3 * Lg * r ^ 2) := by
    intro i
    have hk := (hctrl i).2.2.2 s z
    have hLg1 : 1 ≤ Lg := (hshift i).hL
    have hin := (le_abs_self _).trans (abs_real_inner_le_norm (y i - x i)
      (Channel.posteriorMean prior (u i) (x i) -
        Real.exp (u i - s) • Channel.posteriorMean prior s z))
    have hprod : ‖y i - x i‖ * ‖Channel.posteriorMean prior (u i) (x i) -
        Real.exp (u i - s) • Channel.posteriorMean prior s z‖ ≤ r * M :=
      mul_le_mul (hr i) (hmean i) (norm_nonneg _) hr0
    have hsq : ‖y i - x i‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hr i) 2
    have hsq' := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 3 * Lg)
    linarith only [hk, hin, hprod, hsq']
  have hsumx : (∑ i, (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (u i) (x i))).toReal) ≤ Q := by
    have h1 := hT.kl
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal hT.Q_nonneg, ENNReal.toReal_sum (fun i _ => hfin_x i)] at h3
    exact h3
  refine
    { scale_pos := hT.scale_pos.trans_le hL
      one_le_D := hT.one_le_D.trans hD
      Q_nonneg := hT.Q_nonneg.trans (by
        have : 0 ≤ (Fintype.card κ : ℝ) * (r * M + 3 * Lg * r ^ 2) := by positivity
        linarith)
      Q_small := hQ'
      delta_nonneg := hT.delta_nonneg.trans (by linarith)
      time_ge := hT.time_ge
      cov_start := hT.cov_start.trans hL
      cov_tested := fun i => (hctrl i).2.1.trans hL3
      exp_start := hT.exp_start.mono_budget hD
      exp_tested := hexp_y
      scale := hT.scale
      disp := fun i => ?_
      kl := ?_ }
  · have hd : channelPosteriorPairDisplacement prior s (u i) z (y i) =
        channelPosteriorPairDisplacement prior s (u i) z (x i) + (y i - x i) := by
      unfold channelPosteriorPairDisplacement
      abel
    rw [hd]
    exact ((norm_add_le _ _).trans (add_le_add (hT.disp i) (hr i))).trans hδ
  · calc _ = ∑ i, ENNReal.ofReal (klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (u i) (y i))).toReal :=
          Finset.sum_congr rfl (fun i _ => (ENNReal.ofReal_toReal (hfin_y i)).symm)
      _ ≤ ∑ i, ENNReal.ofReal ((klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (u i) (x i))).toReal + (r * M + 3 * Lg * r ^ 2)) :=
          Finset.sum_le_sum (fun i _ => ENNReal.ofReal_le_ofReal (hterm i))
      _ = ENNReal.ofReal (∑ i, ((klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (u i) (x i))).toReal + (r * M + 3 * Lg * r ^ 2))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          have := ENNReal.toReal_nonneg (a := klDiv (Channel.posterior prior s z)
            (Channel.posterior prior (u i) (x i)))
          positivity
      _ ≤ ENNReal.ofReal Q' := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith only [hsumx, hQ]

end Shift

end SqrtDiffusion.Algorithm.DirectApprox
