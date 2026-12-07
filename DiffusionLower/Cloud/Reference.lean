import DiffusionLower.Model.Basic
import SqrtDiffusion.Channel.GaussianNormSquareMGF
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Basic

/-!
# The conditioned Gaussian reference

Source: `main_lower.tex`, Construction `con:conditioned-gaussian-cloud` and
`eq:cloud-local-parameters`, Section 2.2.

Both query constructions draw their private words from a standard Gaussian
conditioned to one public ball, `ρ = γ_m(· ∣ A)` with `A = B(0, 3√m)`.  This
compact reference enforces the support promise from the outset.  The ball
carries at least half the Gaussian mass, so conditioning costs only a factor of
two in every density bound.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DiffusionLower.Cloud

variable {m : ℕ}

/-- The public ball `A = B(0, 3√m)`. -/
def publicBall (m : ℕ) : Set (Euc m) := Metric.closedBall 0 (3 * Real.sqrt m)

theorem measurableSet_publicBall (m : ℕ) : MeasurableSet (publicBall m) :=
  measurableSet_closedBall

/-- The number of active construction coordinates, `eq:cloud-local-parameters`. -/
noncomputable def cloudDim (t₀ dstar : ℝ) : ℕ := ⌊t₀ * dstar / 9⌋₊

/-- The witness radius `r₀ = √(2 m t₀)`, `eq:cloud-local-parameters`. -/
noncomputable def witnessRadius (m : ℕ) (t₀ : ℝ) : ℝ := Real.sqrt (2 * m * t₀)

/-- The complement of the public ball is contained in a norm-square tail. -/
theorem compl_publicBall_subset (m : ℕ) :
    (publicBall m)ᶜ ⊆ {g : Euc m | (9 * m : ℝ) ≤ ‖g‖ ^ 2} := by
  intro g hg
  simp only [publicBall, Metric.mem_closedBall, dist_zero_right, not_le,
    Set.mem_compl_iff] at hg
  have hnn : (0 : ℝ) ≤ 3 * Real.sqrt m := by positivity
  have hsq : (3 * Real.sqrt m) ^ 2 = 9 * m := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
  show (9 * m : ℝ) ≤ ‖g‖ ^ 2
  nlinarith [hg, hnn, hsq, norm_nonneg g]

/-- The Gaussian tail outside the public ball. -/
theorem gaussian_compl_publicBall_le (m : ℕ) :
    (stdGaussian (Euc m)).real (publicBall m)ᶜ ≤ Real.exp (-(7 * m / 4)) := by
  have hint := SqrtDiffusion.Channel.integrable_stdGaussian_exp_norm_sq
    (ι := Fin m) (1 / 4) (by norm_num)
  have hmark := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := stdGaussian (Euc m)) (X := fun g : Euc m => ‖g‖ ^ 2) (t := 1 / 4)
    (9 * m) (by norm_num) hint
  have hmgf : mgf (fun g : Euc m => ‖g‖ ^ 2) (stdGaussian (Euc m)) (1 / 4)
      ≤ Real.exp ((m : ℝ) / 2) := by
    rw [mgf]
    have h := SqrtDiffusion.Channel.integral_stdGaussian_exp_small_norm_sq_le
      (ι := Fin m) (1 / 4) (le_refl _)
    simpa using h
  calc (stdGaussian (Euc m)).real (publicBall m)ᶜ
      ≤ (stdGaussian (Euc m)).real {g : Euc m | (9 * m : ℝ) ≤ ‖g‖ ^ 2} :=
        measureReal_mono (compl_publicBall_subset m) (measure_ne_top _ _)
    _ ≤ Real.exp (-(1 / 4) * (9 * m)) * mgf (fun g : Euc m => ‖g‖ ^ 2)
          (stdGaussian (Euc m)) (1 / 4) := hmark
    _ ≤ Real.exp (-(1 / 4) * (9 * m)) * Real.exp ((m : ℝ) / 2) := by
        gcongr
    _ = Real.exp (-(7 * m / 4)) := by
        rw [← Real.exp_add]; ring_nf

/-- **The public ball carries at least half the Gaussian mass.** -/
theorem half_le_gaussian_publicBall (hm : 1 ≤ m) :
    1 / 2 ≤ (stdGaussian (Euc m)).real (publicBall m) := by
  have htail := gaussian_compl_publicBall_le m
  have hmono : Real.exp (-(7 * m / 4)) ≤ Real.exp (-(7 / 4) : ℝ) := by
    refine Real.exp_le_exp.2 ?_
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hlt : Real.exp (-(7 / 4) : ℝ) < 1 / 2 := by
    have h : (7 / 4 : ℝ) + 1 ≤ Real.exp (7 / 4) := Real.add_one_le_exp _
    have hpos : (0 : ℝ) < Real.exp (7 / 4) := Real.exp_pos _
    rw [show (-(7 / 4) : ℝ) = -(7 / 4) from rfl, Real.exp_neg,
      inv_lt_comm₀ hpos (by norm_num)]
    linarith
  have hsum := measureReal_add_measureReal_compl
    (μ := stdGaussian (Euc m)) (measurableSet_publicBall m)
  have huniv : (stdGaussian (Euc m)).real Set.univ = 1 := by simp [Measure.real]
  rw [huniv] at hsum
  linarith

theorem gaussian_publicBall_ne_zero (hm : 1 ≤ m) :
    (stdGaussian (Euc m)) (publicBall m) ≠ 0 := by
  intro h
  have := half_le_gaussian_publicBall hm
  rw [Measure.real, h] at this
  norm_num at this

/-- The reference prior `ρ = γ_m(· ∣ A)`. -/
noncomputable def reference (m : ℕ) : Measure (Euc m) :=
  (stdGaussian (Euc m))[|publicBall m]

theorem isProbabilityMeasure_reference (hm : 1 ≤ m) :
    IsProbabilityMeasure (reference m) :=
  cond_isProbabilityMeasure (gaussian_publicBall_ne_zero hm)

theorem reference_apply (s : Set (Euc m)) :
    reference m s
      = ((stdGaussian (Euc m)) (publicBall m))⁻¹
        * (stdGaussian (Euc m)) (publicBall m ∩ s) :=
  cond_apply (measurableSet_publicBall m) _ s

/-- Conditioning costs at most a factor of two. -/
theorem reference_le_two_smul (hm : 1 ≤ m) (s : Set (Euc m)) :
    reference m s ≤ 2 * (stdGaussian (Euc m)) s := by
  rw [reference_apply]
  have hhalf : ENNReal.ofReal (1 / 2) ≤ (stdGaussian (Euc m)) (publicBall m) := by
    have h := half_le_gaussian_publicBall hm
    rw [Measure.real] at h
    calc ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal ((stdGaussian (Euc m) (publicBall m)).toReal) :=
          ENNReal.ofReal_le_ofReal h
      _ = (stdGaussian (Euc m)) (publicBall m) :=
          ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hofReal : ENNReal.ofReal (1 / 2) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hofReal] at hhalf
  have hinv : ((stdGaussian (Euc m)) (publicBall m))⁻¹ ≤ 2 := by
    have h := ENNReal.inv_le_inv.2 hhalf
    rwa [inv_inv] at h
  calc ((stdGaussian (Euc m)) (publicBall m))⁻¹
        * (stdGaussian (Euc m)) (publicBall m ∩ s)
      ≤ 2 * (stdGaussian (Euc m)) (publicBall m ∩ s) := by gcongr
    _ ≤ 2 * (stdGaussian (Euc m)) s := by
        gcongr
        exact Set.inter_subset_right

end DiffusionLower.Cloud
