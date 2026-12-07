import DiffusionLower.Dense.Construction

/-!
# Actual fixed-size independent clouds

The fixed-count core of `con:single-cloud`, `eq:xp-iid-book` in the source
snapshot `236b2f`. Every represented word is in the public ball. There is no
conditioning on good realizations and repeated words are retained.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.SquareRoot
noncomputable section

abbrev Word (m : ℕ) := Dense.Word m
abbrev Cloud (m N : ℕ) := Fin N → Word m

def cloudLaw (m N : ℕ) : Measure (Cloud m N) :=
  Measure.pi (fun _ => Dense.wordLaw m)

def empiricalPrior {m N : ℕ} (S : Cloud m N) : Measure (Euc m) :=
  ∑ j : Fin N, ENNReal.ofReal ((N : ℝ)⁻¹) • Measure.dirac (S j : Euc m)

theorem isProbabilityMeasure_cloudLaw {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    IsProbabilityMeasure (cloudLaw m N) := by
  have := Dense.isProbabilityMeasure_wordLaw hm
  unfold cloudLaw
  infer_instance

theorem sum_empiricalWeight {N : ℕ} (hN : 0 < N) :
    ∑ _j : Fin N, (N : ℝ)⁻¹ = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hN.ne')

theorem isProbabilityMeasure_empiricalPrior {m N : ℕ} (hN : 0 < N)
    (S : Cloud m N) : IsProbabilityMeasure (empiricalPrior S) := by
  constructor
  simp only [empiricalPrior, Measure.finsetSum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg N)),
    sum_empiricalWeight hN, ENNReal.ofReal_one]

theorem empiricalPrior_publicBall_compl {m N : ℕ} (S : Cloud m N) :
    empiricalPrior S (Cloud.publicBall m)ᶜ = 0 := by
  classical
  simp only [empiricalPrior, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro j _
  rw [Measure.dirac_apply' _ (Cloud.measurableSet_publicBall m).compl]
  simp [(S j).property]

theorem ae_norm_empiricalPrior_le {m N : ℕ} (S : Cloud m N) :
    ∀ᵐ y ∂empiricalPrior S, ‖y‖ ≤ 3 * Real.sqrt m := by
  have h : ∀ᵐ y ∂empiricalPrior S, y ∈ Cloud.publicBall m :=
    ae_iff.mpr (empiricalPrior_publicBall_compl S)
  simpa only [Cloud.publicBall, Metric.mem_closedBall, dist_zero_right] using h

theorem memLp_id_empiricalPrior {m N : ℕ} (hN : 0 < N) (S : Cloud m N) :
    MemLp id 2 (empiricalPrior S) := by
  have := isProbabilityMeasure_empiricalPrior hN S
  exact MemLp.of_bound (by fun_prop) _ (ae_norm_empiricalPrior_le S)

theorem integrable_empiricalPrior {m N : ℕ} (S : Cloud m N)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Euc m → F) : Integrable f (empiricalPrior S) := by
  apply integrable_finsetSum_measure.mpr
  intro j _
  exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem integral_empiricalPrior {m N : ℕ} (S : Cloud m N)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Euc m → F) :
    ∫ y, f y ∂empiricalPrior S = ∑ j : Fin N, (N : ℝ)⁻¹ • f (S j) := by
  classical
  rw [empiricalPrior, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]
  · intro j _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

theorem cloudLaw_map_eval {m : ℕ} (hm : 1 ≤ m) {N : ℕ} (j : Fin N) :
    (cloudLaw m N).map (fun S => (S j : Euc m)) = Cloud.reference m := by
  have := Dense.isProbabilityMeasure_wordLaw hm
  rw [show (fun S : Cloud m N => (S j : Euc m)) =
    (Subtype.val : Word m → Euc m) ∘ (fun S => S j) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), cloudLaw,
    (measurePreserving_eval (fun _ : Fin N => Dense.wordLaw m) j).map_eq,
    Dense.map_wordLaw]

theorem measurable_coeCloud (m N : ℕ) :
    Measurable (fun S : Cloud m N => fun j : Fin N => (S j : Euc m)) := by
  fun_prop

/-- Every coordinate is an actual independent reference draw after forgetting
its full-measure ball-subtype representation. -/
theorem cloudLaw_map_coe {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (cloudLaw m N).map (fun S => fun j => (S j : Euc m)) =
      Measure.pi (fun _ : Fin N => Cloud.reference m) := by
  have := Dense.isProbabilityMeasure_wordLaw hm
  simpa only [cloudLaw, Dense.map_wordLaw] using
    (Measure.pi_map_pi (μ := fun _ : Fin N => Dense.wordLaw m)
      (f := fun _ => (Subtype.val : Word m → Euc m)) (fun _ => (show Measurable (Subtype.val : Word m → Euc m) from by fun_prop).aemeasurable))

end
end DiffusionLower.SquareRoot
