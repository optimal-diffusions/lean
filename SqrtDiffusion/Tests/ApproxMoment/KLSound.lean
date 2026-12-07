import SqrtDiffusion.Tests.ApproxMoment.KLSoundNodes
import SqrtDiffusion.Tests.ApproxMoment.KLScore

/-! # Soundness and completeness of the forward KL test (main_upper_v3, `lem:forward-kl-test`)

Combination of the delivered pieces: the replica error and Hoeffding median tail
(`approxKLExactStatistic_close_except`), the score error of the median
(`klStatisticError_probability_le`) and the dyadic certificate (`approxKLTarget_certificate`).
Outside the exceptional events `E1` (`|S_KL - S*_KL| > δ`) and `E2` (`|Ŝ_KL - S_KL| > η`),
`|Ŝ_KL - S*_KL| ≤ δ + η` and

* soundness: `Ŝ_KL ≤ crit` implies `KL(ν_{s,z}‖ν_{s+3h,z_+}) ≤ crit + δ + η + 18h²K_H`;
* completeness: `KL ≤ c₀` and `2c₀ + e_up + δ + η ≤ crit` imply `Ŝ_KL ≤ crit`.

See `docs/implementation/T5-v3-kl-sound.md`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-! ### Real-number core -/

/-- Soundness arithmetic: `KL - e_low ≤ S*`, `|Ŝ - S*| ≤ η` and `Ŝ ≤ crit` give `KL ≤ crit + η + e_low`. -/
theorem klSound_real {KL tgt Sh crit lo η : ℝ} (h1 : KL - lo ≤ tgt) (hS : |Sh - tgt| ≤ η)
    (hacc : Sh ≤ crit) : KL ≤ crit + η + lo := by
  have := (abs_le.mp hS).1
  linarith

/-- Completeness arithmetic: `S* ≤ 2KL + e_up`, `|Ŝ - S*| ≤ η`, `KL ≤ c₀` and `2c₀ + e_up + η ≤ crit`
give `Ŝ ≤ crit`. -/
theorem klComplete_real {KL tgt Sh crit up η c0 : ℝ} (h2 : tgt ≤ 2 * KL + up) (hS : |Sh - tgt| ≤ η)
    (hKL : KL ≤ c0) (hm : 2 * c0 + up + η ≤ crit) : Sh ≤ crit := by
  have := (abs_le.mp hS).2
  linarith

/-! ### Deterministic soundness and completeness -/

section Deterministic


/-- **Soundness, deterministic part.** If the exact-score median is within `δ` of `S*_KL` and the computed median
within `η` of the exact-score median, acceptance `Ŝ_KL ≤ crit` bounds the forward KL at the computed Euler
point by `crit + δ + η + 18h²K_H`. -/
theorem approxKL_sound_of_close (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E) {s h κ K0 d1 ah crit δ η : ℝ} {z cache : E}
    {J Jc : ℕ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ) (hJ : 1 ≤ J) {G : Fin Jc → Fin (J + 2) → E}
    (hex : |approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLTarget prior s (Real.exp (3 * h)) J z cache| ≤ δ)
    (hsc : |approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G| ≤ η)
    (hacc : approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G ≤ crit) :
    approxKLForward prior s h z cache ≤ crit + (δ + η) + klDyadicLower κ K0 d1 h := by
  have hc := approxKLTarget_certificate prior hκ hK0 hm hcache hh0 h3 J hJ
  have hS : |approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLTarget prior s (Real.exp (3 * h)) J z cache| ≤ δ + η := by
    have := abs_add_le (approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G)
      (approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G -
        approxKLTarget prior s (Real.exp (3 * h)) J z cache)
    rw [sub_add_sub_cancel] at this
    linarith
  exact klSound_real hc.1 hS hacc

/-- **Completeness, deterministic part.** Under the same closeness, forward KL at most `c₀` with
`2c₀ + e_up + δ + η ≤ crit` forces acceptance. -/
theorem approxKL_complete_of_close (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E) {s h κ K0 d1 ah crit δ η c0 : ℝ} {z cache : E}
    {J Jc : ℕ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ Posterior.forwardMomentsTauStar κ) (hJ : 1 ≤ J) {G : Fin Jc → Fin (J + 2) → E}
    (hex : |approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLTarget prior s (Real.exp (3 * h)) J z cache| ≤ δ)
    (hsc : |approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G| ≤ η)
    (hKL : approxKLForward prior s h z cache ≤ c0)
    (hmargin : 2 * c0 + klDyadicUpper κ K0 d1 h J + (δ + η) ≤ crit) :
    approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G ≤ crit := by
  have hc := approxKLTarget_certificate prior hκ hK0 hm hcache hh0 h3 J hJ
  have hS : |approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLTarget prior s (Real.exp (3 * h)) J z cache| ≤ δ + η := by
    have := abs_add_le (approxKLFieldStatistic field s (Real.exp (3 * h)) ah J Jc z cache G -
      approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G)
      (approxKLExactStatistic prior s (Real.exp (3 * h)) ah J Jc z cache G -
        approxKLTarget prior s (Real.exp (3 * h)) J z cache)
    rw [sub_add_sub_cancel] at this
    linarith
  exact klComplete_real hc.2 hS hKL hmargin

end Deterministic

end SqrtDiffusion.Tests
