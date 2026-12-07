import SqrtDiffusion.Oracle.EstimateLikelihood
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Actual anchor accuracy from the source moment certificate

Jensen reduces the supplied exponential certificate to the matched-mean
premise. The real-order tail bound divides only by a positive deterministic
threshold, including the case of an identically zero anchor error.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Oracle
noncomputable section

/-- Derive the matched-mean moment premise from a genuine exponential certificate. -/
lemma rescaled_exponential_moment {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Θ : Ω → ℝ) (hΘ : Measurable Θ) (hΘ0 : ∀ y, 0 ≤ Θ y)
    (c K D : ℝ) (hc : 0 < c) (hK1 : 1 ≤ K) (hDlower : 2 * K / c ≤ D)
    (hexp : Integrable (fun y => Real.exp (c * Θ y)) ν)
    (hbound : ∫ y, Real.exp (c * Θ y) ∂ν ≤ Real.exp K) :
    Integrable (fun y => Real.exp (Θ y / D)) ν ∧
      (∫ y, Real.exp (Θ y / D) ∂ν) ≤ 2 := by
  have hCD : 2 * K ≤ c * D := by
    have h := (div_le_iff₀ hc).1 hDlower
    nlinarith
  have hD : 0 < D := by nlinarith
  have hCDpos : 0 < c * D := mul_pos hc hD
  let r := 1 / (c * D)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    apply (div_le_iff₀ hCDpos).2
    linarith
  have hcoeff : 1 / D ≤ c := by
    apply (div_le_iff₀ hD).2
    nlinarith
  have hi : Integrable (fun y => Real.exp (Θ y / D)) ν := by
    apply hexp.mono' (by fun_prop)
    filter_upwards [] with y
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_monotone
    calc
      Θ y / D = (1 / D) * Θ y := by ring
      _ ≤ c * Θ y := mul_le_mul_of_nonneg_right hcoeff (hΘ0 y)
  have he (y : Ω) : (Real.exp (c * Θ y)) ^ r = Real.exp (Θ y / D) := by
    rw [← Real.exp_mul]
    congr 1
    dsimp [r]
    field_simp
  have hip : Integrable ((fun z : ℝ => z ^ r) ∘ (fun y => Real.exp (c * Θ y))) ν := by
    have hefun : ((fun z : ℝ => z ^ r) ∘ (fun y => Real.exp (c * Θ y))) =
        fun y => Real.exp (Θ y / D) := funext he
    rw [hefun]
    exact hi
  have hj := (Real.concaveOn_rpow hr.le hr1).le_map_integral
    (Real.continuous_rpow_const hr.le).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun y => (Real.exp_pos (c * Θ y)).le)) hexp hip
  have hj' : (∫ y, Real.exp (Θ y / D) ∂ν) ≤ (∫ y, Real.exp (c * Θ y) ∂ν) ^ r := by
    simpa only [he] using hj
  refine ⟨hi, hj'.trans ?_⟩
  calc
    _ ≤ (Real.exp K) ^ r :=
      Real.rpow_le_rpow (integral_nonneg (fun _ => Real.exp_nonneg _)) hbound hr.le
    _ = Real.exp (K / (c * D)) := by rw [← Real.exp_mul]; dsimp [r]; congr 1; ring
    _ ≤ 2 := Posterior.exp_le_two_of_le_half _ ((div_le_iff₀ hCDpos).2 (by linarith))

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The exact-score anchor under the source's actual exponential moment premises. -/
lemma anchorEstimate_memLp_of_exponential_moment (u a p c K D : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hDlower : 2 * K / c ≤ D)
    (x : E)
    (hexp : Integrable (fun y => Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
      (Channel.posterior prior u x))
    (hbound : ∫ y, Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hsmall : a * p * D ≤ 1 / 32) :
    MemLp (fun g => anchorEstimate (Channel.posteriorMean prior) u a x g -
      Channel.posteriorMean prior u x) (ENNReal.ofReal p) (stdGaussian E) ∧
    eLpNorm (fun g => anchorEstimate (Channel.posteriorMean prior) u a x g -
      Channel.posteriorMean prior u x) (ENNReal.ofReal p) (stdGaussian E) ≤
      ENNReal.ofReal (5 * Real.sqrt (a * p) * D) := by
  have h := rescaled_exponential_moment (Channel.posterior prior u x)
    (fun y => Posterior.matchedMeanStatistic (x - Channel.posteriorMean prior u x)
      (Channel.posteriorFluctuation prior u x y))
    (by unfold Posterior.matchedMeanStatistic Channel.posteriorFluctuation; fun_prop)
    (fun y => Posterior.matchedMeanStatistic_nonneg _ _) c K D hc hK1 hDlower hexp hbound
  have hD : 0 < D := by
    have hCD := (div_le_iff₀ hc).1 hDlower
    nlinarith
  exact Posterior.matched_channel_anchor_memLp_bound prior u a p ha.le hp x D hD h.1 h.2 hsmall

/-- Markov at a real order with an actual deterministic norm upper bound. -/
lemma real_order_norm_tail {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (ν : Measure Ω) (f : Ω → F) (p A κ : ℝ) (hp : 0 < p) (hA : 0 < A) (hκ : 0 < κ)
    (hnorm : eLpNorm f (ENNReal.ofReal p) ν ≤ ENNReal.ofReal A) :
    ν {y | κ * A < ‖f y‖} ≤ ENNReal.ofReal κ ^ (-p) := by
  have hε : ENNReal.ofReal (κ * A) ≠ 0 := by positivity
  have h := meas_ge_le_mul_pow_eLpNorm_enorm (p := ENNReal.ofReal p) (f := f) ν
    (by positivity) ENNReal.ofReal_ne_top hε (by simp)
  simp only [ENNReal.toReal_ofReal hp.le] at h
  have hs : {y | κ * A < ‖f y‖} ⊆ {y | ENNReal.ofReal (κ * A) ≤ ‖f y‖ₑ} := by
    intro y hy
    change ENNReal.ofReal (κ * A) ≤ ‖f y‖ₑ
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hy.le
  apply (measure_mono hs).trans (h.trans ?_)
  calc
    _ ≤ (ENNReal.ofReal (κ * A))⁻¹ ^ p * ENNReal.ofReal A ^ p := by
      gcongr
    _ = ENNReal.ofReal κ ^ (-p) := by
      rw [ENNReal.ofReal_mul hκ.le, ENNReal.mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, ENNReal.one_rpow,
        mul_one, ENNReal.rpow_neg, ENNReal.inv_rpow]
      all_goals simp

/-- Source anchor radius follows from the genuine moment certificate and real-order Markov. -/
lemma anchorEstimate_radius_tail (u a p c K D R κ : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK1 : 1 ≤ K) (hDlower : 2 * K / c ≤ D)
    (hκ : 1 < κ) (hradius : 5 * κ * Real.sqrt (a * p) * D ≤ R / 4) (x : E)
    (hexp : Integrable (fun y => Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
      (Channel.posterior prior u x))
    (hbound : ∫ y, Real.exp (c * Posterior.matchedMeanStatistic
      (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
      ∂Channel.posterior prior u x ≤ Real.exp K)
    (hsmall : a * p * D ≤ 1 / 32) :
    (stdGaussian E) {g | R / 4 < ‖anchorEstimate (Channel.posteriorMean prior) u a x g -
      Channel.posteriorMean prior u x‖} ≤ ENNReal.ofReal κ ^ (-p) := by
  have hnorm := (anchorEstimate_memLp_of_exponential_moment prior u a p c K D
    ha hp hc hK1 hDlower x hexp hbound hsmall).2
  have hD : 0 < D := by
    have hCD := (div_le_iff₀ hc).1 hDlower
    nlinarith
  have hA : 0 < 5 * Real.sqrt (a * p) * D := by positivity
  have h := real_order_norm_tail (stdGaussian E)
    (fun g => anchorEstimate (Channel.posteriorMean prior) u a x g - Channel.posteriorMean prior u x)
    p (5 * Real.sqrt (a * p) * D) κ (by linarith) hA (by linarith) hnorm
  apply (measure_mono (fun g hg => ?_)).trans h
  have hr : κ * (5 * Real.sqrt (a * p) * D) ≤ R / 4 := by nlinarith [hradius]
  exact lt_of_le_of_lt hr hg

end
end SqrtDiffusion.Oracle
