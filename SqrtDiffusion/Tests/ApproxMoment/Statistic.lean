import SqrtDiffusion.Tests.CovarianceTest
import SqrtDiffusion.Tests.PosteriorCertificatePropagation

/-! # Approximate second-moment statistic (main_upper_v2, `lem:approximate-moment-test`)

The statistic is `Ŝ_mom = v⁻² Ŝ_cov + |v⁻¹ m̂₁^{est,+} − m̂^{cache}|²`
(`eq:approximate-moment-statistic`), with `Ŝ_cov` the repo's
`covarianceEstimateStatistic` (anchor fixed, `J_cov` paired probes) and `m̂₁^{est,+}`
the returned estimate of the first positive probe, reused rather than re-evaluated.
The tested quantity is the Frobenius norm of
`A = v⁻² C_u(x) + ζ ζᵀ`, `ζ = v⁻¹ m_u(x) − m̂^{cache}`
(`eq:approximate-second-moment`).

This file contains the definitions, the moment-implied certificates
(`eq:moment-implied-certificates`) for an arbitrary cache, and the deterministic
soundness/completeness of the tolerant decision at critical value `κ L`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The reused probe `m̂₁^{est,+}`: the returned estimate of the positive evaluation of
pair `i₀` (the first positive probe is `i₀ = 0`), chosen before the Gaussians are drawn. -/
def approxMomRetainedProbe (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ) (i₀ : Fin J)
    (gs : Fin J → E × E) : E :=
  covarianceProbeEstimate field u a x anchor (gs i₀).1

/-- `eq:approximate-moment-statistic`; the nominal time is `s + log v` (`v = e^{u-s}`). -/
def approxMomStatistic (field : ℝ → E → E) (s v a : ℝ) (x anchor cache : E) (J : ℕ) (i₀ : Fin J)
    (gs : Fin J → E × E) : ℝ :=
  (v⁻¹) ^ 2 * covarianceEstimateStatistic field (s + Real.log v) a x anchor J gs +
    ‖v⁻¹ • approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs - cache‖ ^ 2

/-- Exact-score counterpart `S_mom`: the same query points, anchor, probes and cache, with the
exact posterior mean in place of the approximate one. -/
def approxMomExactStatistic (prior : Measure E) [IsProbabilityMeasure prior] (s v a : ℝ)
    (x anchor cache : E) (J : ℕ) (i₀ : Fin J) (gs : Fin J → E × E) : ℝ :=
  approxMomStatistic (Channel.posteriorMean prior) s v a x anchor cache J i₀ gs

/-- `ζ_{u,x} = v⁻¹ m_u(x) − m̂^{cache}` of `eq:approximate-second-moment`. -/
def approxMomOffset (prior : Measure E) [IsProbabilityMeasure prior] (s v : ℝ) (cache x : E) : E :=
  testedBaseMean prior s v x - cache

/-- `A_{u,x} = Σ_{u,x} + ζ_{u,x} ζ_{u,x}ᵀ`, with `Σ_{u,x} = v⁻² C_u(x)`. -/
def approxMomMatrix (prior : Measure E) [IsProbabilityMeasure prior] (s v : ℝ) (cache x : E) :
    Matrix ι ι ℝ :=
  testedBaseCovariance prior s v x + meanOffsetMatrix (approxMomOffset prior s v cache x)

/-- The tested quantity `|A_{u,x}|_F`. -/
def approxMomTarget (prior : Measure E) [IsProbabilityMeasure prior] (s v : ℝ) (cache x : E) : ℝ :=
  Real.sqrt (Posterior.frobeniusSq (approxMomMatrix prior s v cache x))

/-- The repo's earlier exact-cache second-moment matrix is the case `cache = m_s(z)`. -/
theorem approxMomMatrix_exactCache (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (z x : E) :
    approxMomMatrix prior s v (Channel.posteriorMean prior s z) x =
      testedSecondMomentMatrix prior s v z x := rfl

theorem approxMomMatrix_posSemidef (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (cache x : E) : (approxMomMatrix prior s v cache x).PosSemidef :=
  ((channelCovarianceMatrix_posSemidef prior _ x).smul (sq_nonneg v⁻¹)).add
    (meanOffsetMatrix_posSemidef _)

/-- `A` is positive semidefinite, so `|Σ|_F ≤ |A|_F`, `|ζ|² ≤ |A|_F`, `|A|_F ≤ |Σ|_F + |ζ|²`. -/
theorem approxMomMatrix_certificates (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (cache x : E) :
    Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) ≤
        approxMomTarget prior s v cache x ∧
      ‖approxMomOffset prior s v cache x‖ ^ 2 ≤ approxMomTarget prior s v cache x ∧
      approxMomTarget prior s v cache x ≤
        Real.sqrt (Posterior.frobeniusSq (testedBaseCovariance prior s v x)) +
          ‖approxMomOffset prior s v cache x‖ ^ 2 :=
  psd_frobenius_meanOffset_bounds _
    ((channelCovarianceMatrix_posSemidef prior _ x).smul (sq_nonneg v⁻¹)) _

theorem approxMomTarget_nonneg (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (cache x : E) : 0 ≤ approxMomTarget prior s v cache x :=
  Real.sqrt_nonneg _

/-- `eq:moment-implied-certificates`: `|Σ|_F ≤ |A|_F`, `|ζ|² ≤ |A|_F`, `|C_u(x)|_F ≤ 4|A|_F`
for `1 ≤ v ≤ 2` and any cache. -/
theorem approxMom_momentImplied_certificates (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hvlo : 1 ≤ v) (hvhi : v ≤ 2) (cache x : E) :
    (v⁻¹) ^ 2 * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) ≤
        approxMomTarget prior s v cache x ∧
      ‖approxMomOffset prior s v cache x‖ ^ 2 ≤ approxMomTarget prior s v cache x ∧
      Real.sqrt (Posterior.frobeniusSq
          (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) ≤
        4 * approxMomTarget prior s v cache x := by
  have hv : v ≠ 0 := by linarith
  have hc := approxMomMatrix_certificates prior s v cache x
  rw [frobenius_testedBaseCovariance] at hc
  refine ⟨hc.1, hc.2.1, ?_⟩
  have heq : Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) =
      v ^ 2 * ((v⁻¹) ^ 2 * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x))) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hv, one_pow, one_mul]
  rw [heq]
  exact mul_le_mul (by nlinarith : v ^ 2 ≤ 4) hc.1 (by positivity) (by norm_num)

/-! ### Real-number core of soundness and completeness -/

theorem approxMom_inv_sqrt_two_ge : (5 : ℝ) / 8 ≤ 1 / Real.sqrt 2 := by
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply (le_div_iff₀ hspos).mpr
  nlinarith

theorem approxMom_sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Soundness core: acceptance at critical value `κ L` gives `F ≤ 17 κL / 2`, `|ζ|² ≤ 9κL/4`
and `|A|_F ≤ 11 κ L`. -/
theorem approxMom_core_sound (v κ L θ Eadd ρ₀ ρ₁ F Scov W Zn A : ℝ)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hκ : 0 < κ) (hL : 0 ≤ L) (hθ : θ ≤ 1 / 8)
    (hE : Eadd ≤ κ * L / 4) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hF : 0 ≤ F) (hS : 0 ≤ Scov)
    (hZn : 0 ≤ Zn) (hlo : (1 / Real.sqrt 2 - θ) * F - Eadd ≤ Scov)
    (hstat : (v⁻¹) ^ 2 * Scov + W ^ 2 ≤ κ * L)
    (hZ : Zn ≤ W + (ρ₀ + ρ₁ * F)) (hA : A ≤ (v⁻¹) ^ 2 * F + Zn ^ 2)
    (hρ : (ρ₀ + ρ₁ * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    F ≤ 17 / 2 * (κ * L) ∧ Zn ^ 2 ≤ 9 / 4 * (κ * L) ∧ A ≤ 11 * (κ * L) := by
  have hv0 : 0 < v := by linarith
  have hkL : 0 ≤ κ * L := mul_nonneg hκ.le hL
  have hinv : v⁻¹ ≤ 1 := (inv_le_one₀ hv0).mpr hv1
  have hinv0 : 0 < v⁻¹ := inv_pos.mpr hv0
  have ht1 : (v⁻¹) ^ 2 ≤ 1 := by nlinarith
  have ht0 : 0 ≤ (v⁻¹) ^ 2 := sq_nonneg _
  have hW2 : W ^ 2 ≤ κ * L := by nlinarith [mul_nonneg ht0 hS]
  have hScov : Scov ≤ 4 * (κ * L) := by
    have h1 : (v⁻¹) ^ 2 * Scov ≤ κ * L := by nlinarith [sq_nonneg W]
    have h2 : Scov = v ^ 2 * ((v⁻¹) ^ 2 * Scov) := by field_simp
    rw [h2]
    calc v ^ 2 * ((v⁻¹) ^ 2 * Scov) ≤ v ^ 2 * (κ * L) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg v)
      _ ≤ 4 * (κ * L) := mul_le_mul_of_nonneg_right (by nlinarith) hkL
  have hslope : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 - θ := by
    have := approxMom_inv_sqrt_two_ge
    linarith
  have hFle : F ≤ 17 / 2 * (κ * L) := by
    have := mul_le_mul_of_nonneg_right hslope hF
    linarith
  have hρbar : ρ₀ + ρ₁ * F ≤ ρ₀ + ρ₁ * (9 * κ * L) := by
    have : F ≤ 9 * κ * L := by linarith
    nlinarith
  have hρnn : 0 ≤ ρ₀ + ρ₁ * F := by positivity
  have hρsq : (ρ₀ + ρ₁ * F) ^ 2 ≤ κ * L / 8 :=
    (pow_le_pow_left₀ hρnn hρbar 2).trans hρ
  have hZsq : Zn ^ 2 ≤ 9 / 4 * (κ * L) := by
    have h1 : Zn ^ 2 ≤ (W + (ρ₀ + ρ₁ * F)) ^ 2 := pow_le_pow_left₀ hZn hZ 2
    nlinarith [sq_nonneg (W - (ρ₀ + ρ₁ * F))]
  refine ⟨hFle, hZsq, ?_⟩
  have htF : (v⁻¹) ^ 2 * F ≤ F := by nlinarith
  linarith

/-- Completeness core: `|A|_F ≤ κ L / 20` forces acceptance. -/
theorem approxMom_core_complete (v κ L θ Eadd ρ₀ ρ₁ F Scov W Zn A : ℝ)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hκ : 0 < κ) (hL : 0 ≤ L) (hθ : θ ≤ 1 / 8)
    (hE : Eadd ≤ κ * L / 4) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hF : 0 ≤ F) (hW : 0 ≤ W)
    (hup : Scov ≤ (Real.sqrt 2 + θ) * F + Eadd)
    (hSigA : (v⁻¹) ^ 2 * F ≤ A) (hζA : Zn ^ 2 ≤ A) (hAle : A ≤ κ * L / 20)
    (hWZ : W ≤ Zn + (ρ₀ + ρ₁ * F))
    (hρ : (ρ₀ + ρ₁ * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    (v⁻¹) ^ 2 * Scov + W ^ 2 ≤ κ * L := by
  have hv0 : 0 < v := by linarith
  have hkL : 0 ≤ κ * L := mul_nonneg hκ.le hL
  have hinv : v⁻¹ ≤ 1 := (inv_le_one₀ hv0).mpr hv1
  have hinv0 : 0 < v⁻¹ := inv_pos.mpr hv0
  have ht1 : (v⁻¹) ^ 2 ≤ 1 := by nlinarith
  have ht0 : 0 ≤ (v⁻¹) ^ 2 := sq_nonneg _
  have hFle : F ≤ 4 * A := by
    have h2 : F = v ^ 2 * ((v⁻¹) ^ 2 * F) := by field_simp
    rw [h2]
    have hA0 : 0 ≤ A := (sq_nonneg _).trans hζA
    calc v ^ 2 * ((v⁻¹) ^ 2 * F) ≤ v ^ 2 * A := mul_le_mul_of_nonneg_left hSigA (sq_nonneg v)
      _ ≤ 4 * A := mul_le_mul_of_nonneg_right (by nlinarith) hA0
  have hF5 : F ≤ κ * L / 5 := by linarith
  have hsq2 : Real.sqrt 2 + θ ≤ 2 := by
    have := approxMom_sqrt_two_le
    linarith
  have hScov : Scov ≤ 13 / 20 * (κ * L) := by
    have := mul_le_mul_of_nonneg_right hsq2 hF
    linarith
  have hts : (v⁻¹) ^ 2 * Scov ≤ 13 / 20 * (κ * L) := by
    calc (v⁻¹) ^ 2 * Scov ≤ (v⁻¹) ^ 2 * (13 / 20 * (κ * L)) :=
          mul_le_mul_of_nonneg_left hScov ht0
      _ ≤ 1 * (13 / 20 * (κ * L)) :=
          mul_le_mul_of_nonneg_right ht1 (by positivity)
      _ = _ := one_mul _
  have hρbar : ρ₀ + ρ₁ * F ≤ ρ₀ + ρ₁ * (9 * κ * L) := by
    have : F ≤ 9 * κ * L := by linarith
    nlinarith
  have hρnn : 0 ≤ ρ₀ + ρ₁ * F := by positivity
  have hρsq : (ρ₀ + ρ₁ * F) ^ 2 ≤ κ * L / 8 :=
    (pow_le_pow_left₀ hρnn hρbar 2).trans hρ
  have hW2 : W ^ 2 ≤ 7 / 20 * (κ * L) := by
    have h1 : W ^ 2 ≤ (Zn + (ρ₀ + ρ₁ * F)) ^ 2 := pow_le_pow_left₀ hW hWZ 2
    nlinarith [sq_nonneg (Zn - (ρ₀ + ρ₁ * F))]
  linarith

/-! ### Repo-level deterministic decision -/

private theorem approxMom_offset_sub_le (prior : Measure E) [IsProbabilityMeasure prior]
    (s v : ℝ) (hv1 : 1 ≤ v) (cache x p : E) :
    ‖approxMomOffset prior s v cache x - (v⁻¹ • p - cache)‖ ≤
      ‖p - Channel.posteriorMean prior (s + Real.log v) x‖ := by
  have hv0 : 0 < v := by linarith
  have hinv : v⁻¹ ≤ 1 := (inv_le_one₀ hv0).mpr hv1
  have heq : approxMomOffset prior s v cache x - (v⁻¹ • p - cache) =
      v⁻¹ • (Channel.posteriorMean prior (s + Real.log v) x - p) := by
    unfold approxMomOffset testedBaseMean
    module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0), norm_sub_rev]
  calc v⁻¹ * ‖p - Channel.posteriorMean prior (s + Real.log v) x‖
      ≤ 1 * ‖p - Channel.posteriorMean prior (s + Real.log v) x‖ :=
        mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
    _ = _ := one_mul _

theorem approxMom_covarianceStatistic_nonneg (field : ℝ → E → E) (u a : ℝ) (x anchor : E)
    (J : ℕ) (gs : Fin J → E × E) : 0 ≤ covarianceEstimateStatistic field u a x anchor J gs :=
  Real.sqrt_nonneg _

/-- Soundness from the sandwich: acceptance gives `|C_u(x)|_F ≤ 17κL/2`, retained-probe accuracy
`ρ₀ + 9 ρ₁ κ L`, and `|A|_F ≤ 11 κ L`. -/
theorem approxMom_soundness_of_sandwich (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a κ L θ Eadd ρ₀ ρ₁ : ℝ) (x anchor cache : E) (J : ℕ)
    (i₀ : Fin J) (gs : Fin J → E × E)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hκ : 0 < κ) (hL : 0 ≤ L) (hθ : θ ≤ 1 / 8)
    (hE : Eadd ≤ κ * L / 4) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁)
    (hlo : (1 / Real.sqrt 2 - θ) * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) - Eadd ≤
      covarianceEstimateStatistic field (s + Real.log v) a x anchor J gs)
    (hprobe : ‖approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs -
        Channel.posteriorMean prior (s + Real.log v) x‖ ≤
      ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)))
    (hρ : (ρ₀ + ρ₁ * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    approxMomStatistic field s v a x anchor cache J i₀ gs ≤ κ * L →
      Real.sqrt (Posterior.frobeniusSq
          (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) ≤ 17 / 2 * (κ * L) ∧
        ‖approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs -
          Channel.posteriorMean prior (s + Real.log v) x‖ ≤ ρ₀ + ρ₁ * (9 * κ * L) ∧
        approxMomTarget prior s v cache x ≤ 11 * (κ * L) := by
  intro hacc
  have hdiff := approxMom_offset_sub_le prior s v hv1 cache x
    (approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs)
  have hcert := approxMomMatrix_certificates prior s v cache x
  rw [frobenius_testedBaseCovariance] at hcert
  have hZ : ‖approxMomOffset prior s v cache x‖ ≤
      ‖v⁻¹ • approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs - cache‖ +
        (ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
          (Posterior.channelCovarianceMatrix prior (s + Real.log v) x))) := by
    have h2 : ‖approxMomOffset prior s v cache x -
        (v⁻¹ • approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs - cache)‖ ≤
        ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
          (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) := hdiff.trans hprobe
    have h3 := norm_sub_norm_le (approxMomOffset prior s v cache x)
      (v⁻¹ • approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs - cache)
    linarith
  have hS := approxMom_covarianceStatistic_nonneg field (s + Real.log v) a x anchor J gs
  have hFnn : 0 ≤ Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) := Real.sqrt_nonneg _
  have hcore := approxMom_core_sound v κ L θ Eadd ρ₀ ρ₁ _ _ _ _ _ hv1 hv2 hκ hL hθ hE hρ₀ hρ₁ hFnn hS
    (norm_nonneg _) hlo hacc hZ hcert.2.2 hρ
  refine ⟨hcore.1, ?_, hcore.2.2⟩
  have hkL : 0 ≤ κ * L := mul_nonneg hκ.le hL
  have : Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) ≤ 9 * κ * L := by
    linarith [hcore.1]
  exact hprobe.trans (by nlinarith)

/-- Deterministic soundness and completeness of the second-moment test at critical value `κ L`,
from a sandwich for `Ŝ_cov` (as supplied by `covarianceEstimateStatistic_sandwich`) and an
accuracy bound `ρ₀ + ρ₁ |C_u(x)|_F` for the retained probe.

* soundness: `Ŝ_mom ≤ κL → |A|_F ≤ 11 κ L`;
* completeness: `|A|_F ≤ κL/20 → Ŝ_mom ≤ κL`. -/
theorem approxMom_decision_of_sandwich (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s v a κ L θ Eadd ρ₀ ρ₁ : ℝ) (x anchor cache : E) (J : ℕ)
    (i₀ : Fin J) (gs : Fin J → E × E)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 2) (hκ : 0 < κ) (hL : 0 ≤ L) (hθ : θ ≤ 1 / 8)
    (hE : Eadd ≤ κ * L / 4) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁)
    (hlo : (1 / Real.sqrt 2 - θ) * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) - Eadd ≤
      covarianceEstimateStatistic field (s + Real.log v) a x anchor J gs)
    (hup : covarianceEstimateStatistic field (s + Real.log v) a x anchor J gs ≤
      (Real.sqrt 2 + θ) * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) + Eadd)
    (hprobe : ‖approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs -
        Channel.posteriorMean prior (s + Real.log v) x‖ ≤
      ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
        (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)))
    (hρ : (ρ₀ + ρ₁ * (9 * κ * L)) ^ 2 ≤ κ * L / 8) :
    (approxMomStatistic field s v a x anchor cache J i₀ gs ≤ κ * L →
        approxMomTarget prior s v cache x ≤ 11 * (κ * L)) ∧
      (approxMomTarget prior s v cache x ≤ κ * L / 20 →
        approxMomStatistic field s v a x anchor cache J i₀ gs ≤ κ * L) := by
  have hdiff := approxMom_offset_sub_le prior s v hv1 cache x
    (approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs)
  have hcert := approxMomMatrix_certificates prior s v cache x
  rw [frobenius_testedBaseCovariance] at hcert
  have hFnn : 0 ≤ Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) := Real.sqrt_nonneg _
  constructor
  · intro hacc
    exact (approxMom_soundness_of_sandwich prior field s v a κ L θ Eadd ρ₀ ρ₁ x anchor cache J i₀ gs
      hv1 hv2 hκ hL hθ hE hρ₀ hρ₁ hlo hprobe hρ hacc).2.2
  · intro hA
    have hWZ : ‖v⁻¹ • approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs - cache‖ ≤
        ‖approxMomOffset prior s v cache x‖ +
          (ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
            (Posterior.channelCovarianceMatrix prior (s + Real.log v) x))) := by
      have h1 := norm_le_insert' (v⁻¹ • approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs - cache)
        (approxMomOffset prior s v cache x)
      have h2 : ‖(v⁻¹ • approxMomRetainedProbe field (s + Real.log v) a x anchor J i₀ gs - cache) -
          approxMomOffset prior s v cache x‖ ≤
          ρ₀ + ρ₁ * Real.sqrt (Posterior.frobeniusSq
            (Posterior.channelCovarianceMatrix prior (s + Real.log v) x)) := by
        rw [norm_sub_rev]
        exact hdiff.trans hprobe
      linarith
    exact approxMom_core_complete v κ L θ Eadd ρ₀ ρ₁ _ _ _ _ _ hv1 hv2 hκ hL hθ hE hρ₀ hρ₁ hFnn
      (norm_nonneg _) hup hcert.1 hcert.2.1 hA hWZ hρ

end SqrtDiffusion.Tests
