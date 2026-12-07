import SqrtDiffusion.Tests.ApproxMoment.KLSoundTarget
import SqrtDiffusion.Tests.ApproxMoment.Statistic

/-! # Node moment conditions of the forward KL test from the accepted second moment tests

`lem:forward-kl-test` needs, at every quadrature posterior, the forward exponential moment bound,
`|Σ_j|_F ≤ L` and `|ζ_j|² ≤ L`; in Lean `Tests.mixedTimeMomentConditions` at the nodes
`v_j = approxKLScale vp J j`.  The forward exponential moment comes from `forwardPosteriorMoments`
at the starting point (the cache enters through the Euler displacement `(v_j - 1)(m̂ - m_s(z))`), the
bounds on `Σ_j`, `ζ_j` from acceptance of the second moment tests at the points `j = 1, ..., J+1`
(`|A_j|_F ≤ L`) and, at `j = 0`, from the starting covariance bound and `|m̂ - m_s(z)|² ≤ d₁`.
See `docs/implementation/T5-v3-kl-sound.md`, §3.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Forward exponential moment at a computed Euler point**: for `1 ≤ v ≤ 1 + min(κ/2, 1)` the posterior at
`(s + log v, z + (v-1) m̂)` has the own-centred exponential moment with exponent `c = forwardMomentsExp κ`
and level `C(K₀ + d₁)`, `‖m̂ - m_s(z)‖² ≤ d₁`. -/
theorem posteriorExpMoment_cachedEuler {s κ K0 d1 v : ℝ} {z cache : EuclideanSpace ℝ ι} (hκ : 0 < κ)
    (hK0 : 0 ≤ K0) (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hv1 : 1 ≤ v)
    (hv2 : v ≤ 1 + min (κ / 2) 1) :
    Posterior.PosteriorExpMoment prior (s + Real.log v) (cachedEulerPoint z cache v)
      (Posterior.forwardMomentsExp κ) (Posterior.forwardMomentsConst κ * (K0 + d1)) := by
  have hvpos : 0 < v := by linarith
  have hv2' : v ≤ 2 := by have := min_le_right (κ / 2) 1; linarith
  set τ := Real.log v with hτdef
  have hτ0 : 0 ≤ τ := Real.log_nonneg hv1
  have hτ : τ ≤ Posterior.forwardMomentsTauStar κ := by
    unfold Posterior.forwardMomentsTauStar
    exact Real.log_le_log hvpos hv2
  set δ := cache - Channel.posteriorMean prior s z with hδ
  set Δ : EuclideanSpace ℝ ι := (v - 1) • δ with hΔ
  have hpt : cachedEulerPoint z cache v = Posterior.channelEulerPoint prior s τ z Δ := by
    unfold cachedEulerPoint Posterior.channelEulerPoint
    rw [hτdef, Real.exp_log hvpos, hΔ, hδ]
    module
  obtain ⟨-, hI, -, -⟩ := Posterior.forwardPosteriorMoments prior s τ z Δ hκ hK0 hm hτ0 hτ
  have hΔsq : ‖Δ‖ ^ 2 ≤ d1 := by
    rw [hΔ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 : (v - 1) ^ 2 ≤ 1 := by nlinarith
    calc (v - 1) ^ 2 * ‖δ‖ ^ 2 ≤ 1 * ‖δ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ d1 := by rw [one_mul]; exact hcache
  rw [hpt]
  refine ⟨hI.1, hI.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hC := (Posterior.forwardMomentsConst_pos κ).le
  exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- **Node moment conditions from the accepted tests.** Suppose the starting exponential moment, the cache error
`‖m̂ - m_s(z)‖² ≤ d₁ ≤ L`, the starting covariance bound `|C_s(z)|_F ≤ L` and, at every node `j ≠ 0`,
`|A_j|_F ≤ L` (acceptance of the second moment test at `(s + log v_j, z_j)` with the cache `m̂`). Then
`mixedTimeMomentConditions` holds at every node with exponent `c = forwardMomentsExp κ`, `C₀ = 1`,
`D = max{1, L, C(K₀ + d₁)}`. -/
theorem approxKL_nodeMomentConditions {s κ K0 d1 L vp : ℝ} {z cache : EuclideanSpace ℝ ι} {J : ℕ}
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hd1L : d1 ≤ L)
    (hvp1 : 1 ≤ vp) (hvp2 : vp ≤ 1 + min (κ / 2) 1)
    (hcov0 : Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hnode : ∀ j : Fin (J + 2), j ≠ 0 →
      approxMomTarget prior s (approxKLScale vp J j) cache (approxKLPoint vp J z cache j) ≤ L)
    (j : Fin (J + 2)) :
    mixedTimeMomentConditions prior s z cache (approxKLScale vp J j) (Posterior.forwardMomentsExp κ) 1
      (max 1 (max L (Posterior.forwardMomentsConst κ * (K0 + d1)))) L := by
  have hv1 := one_le_approxKLScale hvp1 J j
  have hvle := approxKLScale_le hvp1 J j
  have hv2 : approxKLScale vp J j ≤ 1 + min (κ / 2) 1 := hvle.trans hvp2
  have hv2' : approxKLScale vp J j ≤ 2 := by have := min_le_right (κ / 2) 1; linarith
  have hvpos : 0 < approxKLScale vp J j := by linarith
  have hexp := posteriorExpMoment_cachedEuler prior hκ hK0 hm hcache hv1 hv2
  have hpt : approxKLPoint vp J z cache j = cachedEulerPoint z cache (approxKLScale vp J j) := rfl
  have h0 : approxKLScale vp J ((0 : Fin (J + 2)) : ℕ) = 1 := approxKLScale_zero vp J
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      rw [h0]
      have : mixedTimeMeanOffset prior s z cache 1 = Channel.posteriorMean prior s z - cache := by
        simp [mixedTimeMeanOffset, cachedEulerPoint]
      rw [this, norm_sub_rev]
      exact hcache.trans hd1L
    · have := (approxMom_momentImplied_certificates prior s _ hv1 hv2' cache
        (cachedEulerPoint z cache (approxKLScale vp J j))).2.1
      have h2 := hnode j hj
      rw [hpt] at h2
      exact this.trans h2
  · rw [mixedTimeCovarianceMatrix_eq_scaled prior s z cache hvpos]
    by_cases hj : j = 0
    · subst hj
      rw [h0]
      simp only [inv_one, one_pow, one_smul, Real.log_one, add_zero, cachedEulerPoint, sub_self, zero_smul]
      exact hcov0
    · have := (approxMom_momentImplied_certificates prior s _ hv1 hv2' cache
        (cachedEulerPoint z cache (approxKLScale vp J j))).1
      have h2 := hnode j hj
      rw [hpt] at h2
      change Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s _ _)) ≤ L
      rw [frobenius_testedBaseCovariance]
      exact this.trans h2
  · simpa [mixedTimeResidual, fluctuationStatistic, Posterior.channelExpMomentStatistic,
      Posterior.eulerTiltStatistic] using hexp.1
  · have h := hexp.2
    refine le_trans (le_of_eq_of_le ?_ h) (Real.exp_le_exp.mpr ?_)
    · simp [mixedTimeResidual, fluctuationStatistic, Posterior.channelExpMomentStatistic,
        Posterior.eulerTiltStatistic]
    · rw [one_mul]
      exact (le_max_right _ _).trans' ((le_max_right _ _).trans' le_rfl)

end SqrtDiffusion.Tests
