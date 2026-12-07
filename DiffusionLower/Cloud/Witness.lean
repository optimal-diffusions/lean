import DiffusionLower.Cloud.SmallBall
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The witness set carries the private mass

Source: `main_lower.tex`, Lemma `lem:private-witness`, `eq:common-witness-mass`:
"A sample from `Y_j + N(0, t₀ I_m)` lies in `B(Y_j, r₀)` whenever `|G|² ≤ 2m`,
an event of probability at least `1 - e^{-cm}`."

With `r₀ = √(2 m t₀)` the condition `‖√t₀ G‖ ≤ r₀` is exactly `‖G‖² ≤ 2m`, and
Chernoff's inequality on `‖G‖²` bounds the complement by `(2/e)^{m/2}`.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal

namespace DiffusionLower.Cloud

variable {m : ℕ}

/-- **The `χ²` tail:** `ℙ{‖G‖² ≥ 2m} ≤ (2/e)^{m/2}`. -/
theorem gaussian_normSq_tail (m : ℕ) :
    (stdGaussian (Euc m)).real {g : Euc m | (2 * m : ℝ) ≤ ‖g‖ ^ 2}
      ≤ (2 / Real.exp 1) ^ ((m : ℝ) / 2) := by
  have hint := SqrtDiffusion.Channel.integrable_stdGaussian_exp_norm_sq
    (ι := Fin m) (1 / 4) (by norm_num)
  have hmark := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := stdGaussian (Euc m)) (X := fun g : Euc m => ‖g‖ ^ 2) (t := 1 / 4)
    (2 * m) (by norm_num) hint
  have hmgf : mgf (fun g : Euc m => ‖g‖ ^ 2) (stdGaussian (Euc m)) (1 / 4)
      = (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [mgf, SqrtDiffusion.Channel.integral_stdGaussian_exp_norm_sq (ι := Fin m) (1 / 4)
      (by norm_num)]
    simp only [Fintype.card_fin]
    rw [show (1 : ℝ) - 2 * (1 / 4) = (2 : ℝ)⁻¹ by norm_num, neg_div,
      Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
  rw [hmgf] at hmark
  refine hmark.trans (le_of_eq ?_)
  rw [Real.div_rpow (by norm_num) (Real.exp_pos 1).le, Real.exp_one_rpow,
    show -(1 / 4 : ℝ) * (2 * m) = -((m : ℝ) / 2) by ring, Real.exp_neg]
  field_simp

/-- A noisy sample from a word stays inside its witness ball with probability at
least `1 - (2/e)^{m/2}`. -/
theorem gaussian_witness_prob {t₀ : ℝ} (ht₀ : 0 < t₀) :
    1 - (2 / Real.exp 1) ^ ((m : ℝ) / 2)
      ≤ (stdGaussian (Euc m)).real
          {g : Euc m | ‖Real.sqrt t₀ • g‖ ≤ witnessRadius m t₀} := by
  have hs : (0 : ℝ) < Real.sqrt t₀ := Real.sqrt_pos.2 ht₀
  have hset : {g : Euc m | ‖Real.sqrt t₀ • g‖ ≤ witnessRadius m t₀}
      = {g : Euc m | ‖g‖ ^ 2 ≤ (2 * m : ℝ)} := by
    ext g
    have hsq : ‖Real.sqrt t₀ • g‖ ^ 2 = t₀ * ‖g‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, Real.sq_sqrt ht₀.le]
    have hrsq : (witnessRadius m t₀) ^ 2 = 2 * m * t₀ := by
      rw [witnessRadius, Real.sq_sqrt]
      positivity
    have hiff := sq_le_sq₀ (norm_nonneg (Real.sqrt t₀ • g))
      (Real.sqrt_nonneg (2 * m * t₀))
    simp only [Set.mem_ofPred_eq]
    rw [show witnessRadius m t₀ = Real.sqrt (2 * m * t₀) from rfl, ← hiff, hsq,
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2 * m * t₀)]
    constructor
    · intro h
      nlinarith [h]
    · intro h
      nlinarith [h]
  rw [hset]
  have hmeasS : MeasurableSet {g : Euc m | ‖g‖ ^ 2 ≤ (2 * m : ℝ)} :=
    measurableSet_le (by fun_prop) measurable_const
  have hcompl := measureReal_add_measureReal_compl
    (μ := stdGaussian (Euc m)) hmeasS
  have huniv : (stdGaussian (Euc m)).real Set.univ = 1 := by simp [Measure.real]
  rw [huniv] at hcompl
  have hsub : {g : Euc m | ‖g‖ ^ 2 ≤ (2 * m : ℝ)}ᶜ
      ⊆ {g : Euc m | (2 * m : ℝ) ≤ ‖g‖ ^ 2} := by
    intro g hg
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le] at hg ⊢
    linarith
  have hmono := measureReal_mono (μ := stdGaussian (Euc m)) hsub (measure_ne_top _ _)
  have htail := gaussian_normSq_tail m
  linarith

/-- The smoothed law's mass of a set, as an average over the prior. -/
theorem smoothed_apply (π : Measure (Euc m)) [SFinite π] (t : ℝ)
    {Γ : Set (Euc m)} (hΓ : MeasurableSet Γ) :
    smoothed π t Γ
      = ∫⁻ y, (stdGaussian (Euc m)) {g : Euc m | y + Real.sqrt t • g ∈ Γ} ∂π := by
  have hf : Measurable fun p : Euc m × Euc m => p.1 + Real.sqrt t • p.2 := by fun_prop
  rw [smoothed, Measure.map_apply hf hΓ, Measure.prod_apply (hf hΓ)]
  rfl

/-- The witness probability is a genuine probability. -/
theorem witness_prob_nonneg (m : ℕ) : 0 ≤ 1 - (2 / Real.exp 1) ^ ((m : ℝ) / 2) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h1 : (2 : ℝ) / Real.exp 1 ≤ 1 := by
    rw [div_le_one (Real.exp_pos 1)]
    exact he
  have h2 : (2 / Real.exp 1) ^ ((m : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (by positivity) h1 (by positivity)
  linarith

/-- **`eq:common-witness-mass`:** the smoothed target keeps the private mass on
the union of the witness balls, up to `(2/e)^{m/2}`. -/
theorem witness_mass_ge {t₀ : ℝ} (ht₀ : 0 < t₀) {N : ℕ} (Y : Fin N → Euc m)
    (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j)
    (ν : Measure (Euc m)) [SFinite ν]
    (hν : (∑ j : Fin N, ENNReal.ofReal (a j) • Measure.dirac (Y j)) ≤ ν) :
    ENNReal.ofReal ((1 - (2 / Real.exp 1) ^ ((m : ℝ) / 2)) * ∑ j, a j)
      ≤ smoothed ν t₀ (⋃ j : Fin N, closedBall (Y j) (witnessRadius m t₀)) := by
  classical
  set p : ℝ := 1 - (2 / Real.exp 1) ^ ((m : ℝ) / 2) with hp
  have hp0 : 0 ≤ p := witness_prob_nonneg m
  set Γ : Set (Euc m) := ⋃ j : Fin N, closedBall (Y j) (witnessRadius m t₀) with hΓdef
  have hΓ : MeasurableSet Γ :=
    MeasurableSet.iUnion fun j => measurableSet_closedBall
  set h : Euc m → ℝ≥0∞ :=
    fun y => (stdGaussian (Euc m)) {g : Euc m | y + Real.sqrt t₀ • g ∈ Γ} with hhdef
  have hword : ∀ j : Fin N, ENNReal.ofReal p ≤ h (Y j) := by
    intro j
    have hsub : {g : Euc m | ‖Real.sqrt t₀ • g‖ ≤ witnessRadius m t₀}
        ⊆ {g : Euc m | Y j + Real.sqrt t₀ • g ∈ Γ} := by
      intro g hg
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hg
    refine le_trans ?_ (measure_mono hsub)
    have hprob := gaussian_witness_prob (m := m) ht₀
    rw [Measure.real] at hprob
    calc ENNReal.ofReal p
        ≤ ENNReal.ofReal
            (((stdGaussian (Euc m))
              {g : Euc m | ‖Real.sqrt t₀ • g‖ ≤ witnessRadius m t₀}).toReal) :=
          ENNReal.ofReal_le_ofReal hprob
      _ = _ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hmeasH : Measurable h := by
    rw [hhdef]
    have hf : Measurable fun q : Euc m × Euc m => q.1 + Real.sqrt t₀ • q.2 := by fun_prop
    exact measurable_measure_prodMk_left (hf hΓ)
  rw [smoothed_apply ν t₀ hΓ]
  refine le_trans ?_ (lintegral_mono' hν (le_refl h))
  rw [lintegral_finsetSum_measure]
  have hsum : ∀ j : Fin N, ENNReal.ofReal (a j) * ENNReal.ofReal p
      ≤ ∫⁻ y, h y ∂(ENNReal.ofReal (a j) • Measure.dirac (Y j)) := by
    intro j
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeasH]
    exact mul_le_mul' (le_refl _) (hword j)
  calc ENNReal.ofReal (p * ∑ j, a j)
      = ∑ j : Fin N, ENNReal.ofReal (a j) * ENNReal.ofReal p := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
          (fun j _ => mul_nonneg hp0 (ha j))]
        exact Finset.sum_congr rfl fun j _ => by
          rw [ENNReal.ofReal_mul hp0, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _ => hsum j

end DiffusionLower.Cloud
