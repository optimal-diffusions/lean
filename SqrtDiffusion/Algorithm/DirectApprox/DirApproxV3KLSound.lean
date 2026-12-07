import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgAccepted
import SqrtDiffusion.Tests.ApproxMoment.KLSoundProbability
import SqrtDiffusion.Posterior.DyadicKLEulerMoments
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPrefix

/-! # `main_upper_v3`: the KL fields of the certificates from the accepted forward KL test

Program-level consequences of `Tests/ApproxMoment/KLSound*.lean`:

* `dirApproxV3KL_forwardKL_of_accepted`: acceptance of the coarse step (the forward KL stage included) bounds
  the forward KL between the posteriors at the starting point and the computed Euler look-ahead point by `2 𝔏₂⁻¹`,
  outside the exceptional events `E1`, `E2` (closeness hypotheses `hex`, `hsc`);
* `klCert_klDiv_le`: the `ENNReal` form `klDiv ≤ ofReal (2/b)` consumed as `RhoGood.kl_euler` (exact cache);
* `klEulerFamily_of_tests`: the intermediate Euler points (`lem:kl-euler-moments`, exact cache): second moments
  and forward KL at every `θ ∈ [0, 1]`, from the accepted starting covariance and look-ahead second moment tests
  and the forward KL certificate.

See `docs/implementation/T5-v3-kl-sound.md`, §4.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace SqrtDiffusion.Algorithm.Execution

open ScoreProgram Predictor Posterior

variable {ι : Type*} [Fintype ι]

/-- **The accepted coarse step bounds the forward KL** (soundness of the forward KL test at tolerance
`ℓ = P.ℓmix`, critical value `P.κmix ℓ`, `P.κmix ≤ 1`).  The raw cache is `m̂_s(z)`; the hypotheses are the
starting exponential moment, the raw cache error `d₁`, the quadrature margin `e_low ≤ ϑℓ`, and the closeness of the exact-score
median to `S*_KL` (event `E1`) and of the computed median to the exact-score median (event `E2`), both `ϑℓ`. -/
theorem dirApproxV3KL_forwardKL_of_accepted (P : DirApproxParams) (hJ' : 2 ≤ P.J) (hNv : 0 < P.Nval)
    (s h : ℝ) (z : EuclideanSpace ℝ ι) (sd : DirApproxV3KLSeeds P ι)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (ha : 0 < P.a)
    (hacc : (dirApproxV3KLCoarsePotential P hJ' hNv s h z sd score).accepted = true)
    {κ K0 d1 ϑ : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : PosteriorExpMoment prior s z κ K0)
    (hcache : ‖Oracle.normalizedField score s z - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1)
    (hh0 : 0 ≤ h) (h3 : 3 * h ≤ forwardMomentsTauStar κ) (hℓ : 0 < P.ℓmix) (hϑ : ϑ ≤ 1 / 24)
    (hκt1 : P.κmix ≤ 1)
    (hlow : Tests.klDyadicLower κ K0 d1 h ≤ ϑ * P.ℓmix)
    (hex : |Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov z
        (Oracle.normalizedField score s z) sd.gauss -
      Tests.approxKLTarget prior s (Real.exp (3 * h)) P.J z (Oracle.normalizedField score s z)| ≤
        ϑ * P.ℓmix)
    (hsc : |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov z
        (Oracle.normalizedField score s z) sd.gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov z
        (Oracle.normalizedField score s z) sd.gauss| ≤ ϑ * P.ℓmix) :
    Tests.approxKLForward prior s h z (Oracle.normalizedField score s z) ≤ 2 * P.ℓmix := by
  obtain ⟨cache, c0, cs, -, hc, -, -, -, -, -, hst⟩ :=
    dirApproxV3KLCoarsePotential_accepted_prefix P hJ' hNv s h z sd score ha hacc
  subst hc
  exact Tests.approxKL_sound_constants prior (Oracle.normalizedField score) hκ hK0 hm hcache hh0 h3
    (by omega) hℓ hϑ hκt1 hlow hex hsc hst

/-! ### The KL fields of the certificates -/

section Fields

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`ENNReal` form of the Euler KL certificate** (the field `RhoGood.kl_euler` and the KL hypothesis of the
certificate transfer): `KL(ν_{s,z}‖ν_{s+3h,z_+}) ≤ 2ℓ ≤ 2/b` for `ℓ ≤ 1/b`, at the computed Euler point
`z_+ = z + (e^{3h} - 1) m̂^{cache}`. -/
theorem klCert_klDiv_le {s h ℓ b : ℝ} {z cache : EuclideanSpace ℝ ι}
    (hKL : Tests.approxKLForward prior s h z cache ≤ 2 * ℓ) (hℓb : ℓ ≤ 1 / b) :
    klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (Tests.cachedEulerPoint z cache (Real.exp (3 * h)))) ≤
      ENNReal.ofReal (2 / b) := by
  rw [← ENNReal.ofReal_toReal (klDiv_posterior_pair_ne_top prior s (s + 3 * h) z _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 2 * ℓ ≤ 2 / b := by
    calc 2 * ℓ ≤ 2 * (1 / b) := mul_le_mul_of_nonneg_left hℓb (by norm_num)
      _ = 2 / b := by ring
  exact hKL.trans this

/-- **`RhoGood.kl_euler`** for the exact-score comparison (cache `m_s(z)`, Euler point
`coarseTrajectoryEuler prior s h z`): the exact-score forward KL test gives the field
`klDiv ≤ ofReal (2/b)`. -/
theorem klCert_rhoGood_klEuler {s h ℓ b : ℝ} {z : EuclideanSpace ℝ ι}
    (hKL : Tests.approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ 2 * ℓ)
    (hℓb : ℓ ≤ 1 / b) :
    klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
      ENNReal.ofReal (2 / b) :=
  klCert_klDiv_le prior hKL hℓb

/-- The starting second moment about the cache `m_s(z)` at `v = 1`, `x = z` is the starting covariance. -/
theorem testedSecondMomentMatrix_start (s : ℝ) (z : EuclideanSpace ℝ ι) :
    Tests.testedSecondMomentMatrix prior s 1 z z = channelCovarianceMatrix prior s z := by
  ext i j
  simp only [Tests.testedSecondMomentMatrix, Tests.testedBaseCovariance,
    Tests.testedMeanOffset, Tests.testedBaseMean, inv_one, one_pow, one_smul,
    Real.log_one, add_zero, sub_self]
  change channelCovarianceMatrix prior s z i j + (0 : EuclideanSpace ℝ ι) i * (0 : EuclideanSpace ℝ ι) j = _
  simp

/-- **The intermediate Euler points from the accepted tests** (`lem:kl-euler-moments`, exact cache `m_s(z)`).
Hypotheses: the starting exponential moment, the starting covariance bound `|C_s(z)|_F ≤ L`, the look-ahead
second moment `|A|_F ≤ L` (accepted second moment test, `approxMomTarget` about the cache `m_s(z)`), and the forward KL
certificate `KL ≤ ε` of the Euler point, with the explicit smallness conditions of `kl_euler_moments`.
Conclusion: at every `θ ∈ [0, 1]` the Euler point `z + (v_θ - 1) m_s(z)` has second moment
`≤ e^ε(L + γ̄T)` and forward KL `≤ ε + γ̄ C K₀/c`. -/
theorem klEulerFamily_of_tests {s h κ K0 L ε : ℝ} {z : EuclideanSpace ℝ ι} (hκ : 0 < κ) (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z κ K0) (hh0 : 0 ≤ h) (h3 : 3 * h ≤ forwardMomentsTauStar κ)
    (hL : 0 ≤ L)
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L)
    (hlook : Tests.approxMomTarget prior s (Real.exp (3 * h)) (Channel.posteriorMean prior s z)
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))) ≤ L)
    (hKL : Tests.approxKLForward prior s h z (Channel.posteriorMean prior s z) ≤ ε)
    (hs1 : (Real.exp (3 * h) - 1) ^ 2 / 2 ≤ forwardMomentsExp κ / 2)
    (hs2 : (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0) ≤ forwardMomentsExp κ / 4)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (klScale (Real.exp (3 * h)) θ) z
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (klScale (Real.exp (3 * h)) θ)))) ≤
      Real.exp ε * (L + (Real.exp (3 * h) - 1) ^ 2 / 2 *
        (Real.exp 1 * (4 * (forwardMomentsConst κ * K0) / forwardMomentsExp κ) ^ 2 +
          (8 / forwardMomentsExp κ) ^ 2)) ∧
    (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + Real.log (klScale (Real.exp (3 * h)) θ))
        (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z)
          (klScale (Real.exp (3 * h)) θ)))).toReal ≤
      ε + (Real.exp (3 * h) - 1) ^ 2 / 2 * (forwardMomentsConst κ * K0 / forwardMomentsExp κ) := by
  have hvp1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hvp2 : Real.exp (3 * h) ≤ 1 + min (κ / 2) 1 := exp_le_of_le_forwardMomentsTauStar hκ h3
  have h0 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s 1 z z)) ≤ L := by
    rw [testedSecondMomentMatrix_start]; exact hstart
  have h1 : Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))) ≤ L := hlook
  have hKL' : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + Real.log (Real.exp (3 * h)))
      (Tests.cachedEulerPoint z (Channel.posteriorMean prior s z) (Real.exp (3 * h))))).toReal ≤ ε := by
    rw [Real.log_exp]; exact hKL
  exact kl_euler_moments prior hκ hK0 hm hvp1 hvp2 hL h0 h1 hKL' hs1 hs2 hθ0 hθ1

end Fields

end SqrtDiffusion.Algorithm.Execution
