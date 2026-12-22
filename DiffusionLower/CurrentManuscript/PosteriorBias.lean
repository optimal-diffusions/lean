import DiffusionLower.CurrentManuscript.TruncationBias
import DiffusionLower.CurrentManuscript.PosteriorMoments

/-! The actual posterior likelihood truncation bias in Appendix O. -/

noncomputable section
open MeasureTheory

namespace DiffusionLower.CurrentManuscript
open Cloud.Revised

/-- The covariance bound controls the actual truncated mean by the Bernoulli
variance of the retained-likelihood event. -/
theorem posterior_truncation_bias {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Euc m) (v : ℝ) :
    let E := {y | information m t x y ≤ v}
    ‖∫ y in E, normalizedPosteriorFluctuation m t x y ∂posterior m t x‖ ^ 2 ≤
      (posterior m t x).real E * (1 - (posterior m t x).real E) := by
  let := isProbabilityMeasure_posterior ht hm x
  have hi : Measurable (information m t x) :=
    ((continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')).measurable
  exact covariance_truncation_bias (normalizedPosteriorFluctuation_memLp hm ht x)
    (integral_normalizedPosteriorFluctuation hm ht x)
    (normalizedPosteriorFluctuation_covariance hm ht x)
    (measurableSet_le hi measurable_const)

/-- Outside the critical window the actual truncation bias is exponentially
small, at every positive variance. -/
theorem posterior_truncation_bias_off_window {m : ℕ} (hm : 1 ≤ m)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : Euc m) (v : ℝ)
    (hv : r < |v - ∫ y, information m t x y ∂posterior m t x|) :
    ‖∫ y in {y | information m t x y ≤ v}, normalizedPosteriorFluctuation m t x y
      ∂posterior m t x‖ ^ 2 ≤
      2 * Real.exp (-(1 / 32) * min (r ^ 2 / (m : ℝ)) r) := by
  let := isProbabilityMeasure_posterior ht hm x
  let μ := posterior m t x
  let I := ∫ y, information m t x y ∂μ
  let E : Set (Euc m) := {y | information m t x y ≤ v}
  let T : Set (Euc m) := {y | r < |information m t x y - I|}
  have hi : Measurable (information m t x) :=
    ((continuous_likelihood m t x).log (fun y => (likelihood_pos hm ht x y).ne')).measurable
  have hE : MeasurableSet E := measurableSet_le hi measurable_const
  have htail := posterior_information_tail hm ht hr x
  simp only [centeredInformation] at htail
  have hb := posterior_truncation_bias hm ht x v
  have ha0 : 0 ≤ μ.real E := measureReal_nonneg
  have ha1 : μ.real E ≤ 1 := measureReal_le_one
  have hc0 : 0 ≤ μ.real Eᶜ := measureReal_nonneg
  have hcomp : μ.real Eᶜ = 1 - μ.real E := by
    have h := probReal_add_probReal_compl (μ := μ) hE
    linarith
  have hsmall : μ.real E * (1 - μ.real E) ≤ μ.real T := by
    by_cases hvI : v ≤ I
    · have hvr : v < I - r := by
        change r < |v - I| at hv
        rw [abs_of_nonpos (by linarith)] at hv
        linarith
      have hsub : E ⊆ T := by
        intro y hy
        change information m t x y ≤ v at hy
        change r < |information m t x y - I|
        exact (by linarith : r < -(information m t x y - I)).trans_le (neg_le_abs _)
      exact (mul_le_of_le_one_right ha0 (by linarith)).trans (measureReal_mono hsub)
    · have hvr : I + r < v := by
        change r < |v - I| at hv
        rw [abs_of_nonneg (by linarith)] at hv
        linarith
      have hsub : Eᶜ ⊆ T := by
        intro y hy
        have hy' : v < information m t x y := by simpa only [E, Set.mem_compl_iff,
          Set.mem_ofPred_eq, not_le] using hy
        change r < |information m t x y - I|
        exact (by linarith : r < information m t x y - I).trans_le (le_abs_self _)
      calc
        _ ≤ 1 - μ.real E := mul_le_of_le_one_left (by linarith) ha1
        _ = μ.real Eᶜ := hcomp.symm
        _ ≤ μ.real T := measureReal_mono hsub
  exact hb.trans (hsmall.trans htail)

end DiffusionLower.CurrentManuscript
