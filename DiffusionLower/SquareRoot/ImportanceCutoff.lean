import DiffusionLower.Dense.IndependentSums
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Dimension-free importance-sampling cutoff

Source: `main_lower.tex`, `eq:xp-importance-cutoff`, after Chatterjee--Diaconis.
The probability law is the actual finite iid product. A direct vector truncation
proof gives the source estimate without introducing Gaussian projections.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace DiffusionLower.SquareRoot.ImportanceCutoff
noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The actual target law with likelihood ratio `W` relative to `ρ`. -/
def weightedLaw (ρ : Measure α) (W : α → ℝ) : Measure α :=
  ρ.withDensity (fun y => ENNReal.ofReal (W y))

/-- The literal independent sample law, with no good-sample conditioning. -/
def iidLaw (ρ : Measure α) (n : ℕ) : Measure (Fin n → α) :=
  Measure.pi (fun _ => ρ)

/-- The empirical likelihood. -/
def likelihoodAverage (W : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, W (x i)

/-- The empirical likelihood-weighted vector test. -/
def weightedAverage {m : ℕ} (W : α → ℝ) (v : α → EuclideanSpace ℝ (Fin m))
    (n : ℕ) (x : Fin n → α) : EuclideanSpace ℝ (Fin m) :=
  (n : ℝ)⁻¹ • ∑ i, W (x i) • v (x i)

/-- The information center is integrated under the actual target law. -/
def informationMean (ρ : Measure α) (W : α → ℝ) : ℝ :=
  ∫ y, Real.log (W y) ∂weightedLaw ρ W

variable (ρ : Measure α) {W : α → ℝ}

instance iidLaw_isProbabilityMeasure [IsProbabilityMeasure ρ] (n : ℕ) : IsProbabilityMeasure (iidLaw ρ n) := by
  unfold iidLaw
  infer_instance

/-- Normalization and genuine first-moment integrability make a probability density. -/
theorem weightedLaw_isProbabilityMeasure (hW : Integrable W ρ)
    (hW0 : ∀ y, 0 ≤ W y) (hW1 : ∫ y, W y ∂ρ = 1) :
    IsProbabilityMeasure (weightedLaw ρ W) := by
  constructor
  rw [weightedLaw, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hW (.of_forall hW0), hW1]
  simp

/-- Actual vector change of measure, together with its integrability equivalence. -/
theorem integrable_weightedLaw_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y) (f : α → E) :
    Integrable f (weightedLaw ρ W) ↔ Integrable (fun y => W y • f y) ρ := by
  unfold weightedLaw
  simpa only [ENNReal.toReal_ofReal (hW0 _)] using
    (integrable_withDensity_iff_integrable_smul' hW.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top) (g := f))

theorem integral_weightedLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hW : Measurable W) (hW0 : ∀ y, 0 ≤ W y) (f : α → E) :
    (∫ y, f y ∂weightedLaw ρ W) = ∫ y, W y • f y ∂ρ := by
  unfold weightedLaw
  rw [integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hW0 _)]

/-- The target probability of a measurable set is its actual likelihood integral. -/
theorem weightedLaw_real_eq_integral (hWm : Measurable W)
    (hW0 : ∀ y, 0 ≤ W y) (s : Set α) (hs : MeasurableSet s) :
    (weightedLaw ρ W).real s = ∫ y, s.indicator W y ∂ρ := by
  rw [← integral_indicator_one hs]
  rw [integral_weightedLaw ρ hWm hW0]
  congr 1
  funext y
  by_cases hy : y ∈ s <;> simp [hy]

/-- A bounded test times a genuinely integrable density is genuinely integrable. -/
theorem integrable_weighted_test {m : ℕ} (hW : Integrable W ρ)
    (hW0 : ∀ y, 0 ≤ W y) {v : α → EuclideanSpace ℝ (Fin m)}
    (hv : Measurable v) (hv1 : ∀ y, ‖v y‖ ≤ 1) :
    Integrable (fun y => W y • v y) ρ := by
  apply hW.norm.mono' (hW.aestronglyMeasurable.smul hv.aestronglyMeasurable)
  filter_upwards [] with y
  change ‖W y • v y‖ ≤ ‖W y‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW0 y)]
  simpa [abs_of_nonneg (hW0 y)] using mul_le_mul_of_nonneg_left (hv1 y) (hW0 y)

/-- Bounded tests are genuinely integrable under the actual weighted target law. -/
theorem integrable_test_weightedLaw {m : ℕ} (hWm : Measurable W)
    (hW : Integrable W ρ) (hW0 : ∀ y, 0 ≤ W y)
    {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v)
    (hv1 : ∀ y, ‖v y‖ ≤ 1) : Integrable v (weightedLaw ρ W) :=
  (integrable_weightedLaw_iff ρ hWm hW0 v).mpr
    (integrable_weighted_test ρ hW hW0 hv hv1)

/-- Finite iid averages preserve genuine integrability and their actual mean. -/
theorem integral_average [IsProbabilityMeasure ρ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : α → E} (hf : Integrable f ρ) {n : ℕ} (hn : 0 < n) :
    (∫ x : Fin n → α, (n : ℝ)⁻¹ • ∑ i, f (x i) ∂iidLaw ρ n) = ∫ y, f y ∂ρ := by
  change (∫ x : Fin n → α, (n : ℝ)⁻¹ • ∑ i, f (x i) ∂Measure.pi (fun _ => ρ)) = _
  rw [integral_smul, integral_finsetSum]
  · simp_rw [integral_comp_eval (μ := fun _ : Fin n => ρ) hf.aestronglyMeasurable]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne')]
    exact one_smul _ _
  · intro i _
    exact (measurePreserving_eval (fun _ : Fin n => ρ) i).integrable_comp_of_integrable hf


/-- Genuine integrability of a finite iid average. -/
theorem integrable_average [IsProbabilityMeasure ρ] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E} (hf : Integrable f ρ)
    (n : ℕ) :
    Integrable (fun x : Fin n → α => (n : ℝ)⁻¹ • ∑ i, f (x i)) (iidLaw ρ n) := by
  apply Integrable.smul
  exact integrable_finsetSum Finset.univ (fun i _ =>
    integrable_comp_eval (μ := fun _ : Fin n => ρ) hf)

/-- The exact product coordinate marginal, as a real probability. -/
theorem iidLaw_real_coordinate [IsProbabilityMeasure ρ] (n : ℕ) (i : Fin n)
    {s : Set α} (hs : MeasurableSet s) :
    (iidLaw ρ n).real {x | x i ∈ s} = ρ.real s := by
  apply congrArg ENNReal.toReal
  exact (measurePreserving_eval (fun _ : Fin n => ρ) i).measure_preimage
    hs.nullMeasurableSet

/-- A scalar cutoff retains a genuinely integrable part of the likelihood. -/
def lowWeight (W : α → ℝ) (A : ℝ) (y : α) : ℝ :=
  if W y ≤ A then W y else 0

theorem measurable_lowWeight (hW : Measurable W) (A : ℝ) :
    Measurable (lowWeight W A) := by
  exact hW.ite (measurableSet_le hW measurable_const) measurable_const

/-- Generic lower-cutoff bound. Its target tail is the actual tilted law. -/
theorem likelihoodAverage_probability_le [IsProbabilityMeasure ρ]
    (hWm : Measurable W) (hW : Integrable W ρ) (hW0 : ∀ y, 0 ≤ W y)
    (hW1 : ∫ y, W y ∂ρ = 1) {n : ℕ} (hn : 0 < n)
    {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    (iidLaw ρ n).real {x | b < likelihoodAverage W n x} ≤
      (n : ℝ) / A + (weightedLaw ρ W).real {y | W y ≤ A} / b := by
  classical
  let low := lowWeight W A
  have hlow : Integrable low ρ := by
    change Integrable ({y | W y ≤ A}.indicator W) ρ
    exact hW.indicator (measurableSet_le hWm measurable_const)
  have hlow0 (y : α) : 0 ≤ low y := by
    dsimp [low, lowWeight]
    split_ifs
    · exact hW0 y
    · exact le_refl 0
  have hmean : (∫ y, low y ∂ρ) = (weightedLaw ρ W).real {y | W y ≤ A} := by
    rw [weightedLaw_real_eq_integral ρ hWm hW0 _ (measurableSet_le hWm measurable_const)]
    rfl
  have hhigh : ρ.real {y | A < W y} ≤ 1 / A := by
    have hmono : ρ.real {y | A < W y} ≤ ρ.real {y | A ≤ W y} :=
      measureReal_mono (fun y hy => (show A < W y from hy).le)
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall hW0) hW A
    rw [hW1] at hmk
    apply (le_div_iff₀ hA).mpr
    calc
      ρ.real {y | A < W y} * A ≤ ρ.real {y | A ≤ W y} * A :=
        mul_le_mul_of_nonneg_right hmono hA.le
      _ ≤ 1 := by simpa only [mul_comm] using hmk
  have hunion : (iidLaw ρ n).real {x | ∃ i, A < W (x i)} ≤ (n : ℝ) / A := by
    calc
      _ = (iidLaw ρ n).real (⋃ i : Fin n, {x | A < W (x i)}) := by congr 1; ext x; simp
      _ ≤ ∑ i : Fin n, (iidLaw ρ n).real {x | A < W (x i)} :=
        measureReal_iUnion_fintype_le _
      _ = (n : ℝ) * ρ.real {y | A < W y} := by
        change (∑ i : Fin n, (iidLaw ρ n).real {x | x i ∈ {y | A < W y}}) = _
        simp_rw [iidLaw_real_coordinate ρ n _ (measurableSet_lt measurable_const hWm)]
        simp
      _ ≤ (n : ℝ) / A := by simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg n)
  have hlowavg : Integrable (likelihoodAverage low n) (iidLaw ρ n) := by
    exact integrable_average ρ hlow n
  have hlowavg0 (x : Fin n → α) : 0 ≤ likelihoodAverage low n x :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ => hlow0 _)
  have hlowmk : (iidLaw ρ n).real {x | b < likelihoodAverage low n x} ≤
      (weightedLaw ρ W).real {y | W y ≤ A} / b := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall hlowavg0) hlowavg b
    have havg : (∫ x, likelihoodAverage low n x ∂iidLaw ρ n) = ∫ y, low y ∂ρ :=
      integral_average ρ hlow hn
    rw [havg, hmean] at hmk
    apply (le_div_iff₀ hb).mpr
    calc
      (iidLaw ρ n).real {x | b < likelihoodAverage low n x} * b ≤
          (iidLaw ρ n).real {x | b ≤ likelihoodAverage low n x} * b :=
        mul_le_mul_of_nonneg_right (measureReal_mono (fun x hx => (show b < likelihoodAverage low n x from hx).le)) hb.le
      _ ≤ _ := by simpa only [mul_comm] using hmk
  have hsubset : {x | b < likelihoodAverage W n x} ⊆
      {x | ∃ i, A < W (x i)} ∪ {x | b < likelihoodAverage low n x} := by
    intro x hx
    by_cases he : ∃ i, A < W (x i)
    · exact Or.inl he
    · right
      have hsame : likelihoodAverage W n x = likelihoodAverage low n x := by
        unfold likelihoodAverage
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        have hi : W (x i) ≤ A := le_of_not_gt (fun h => he ⟨i, h⟩)
        simp [low, lowWeight, hi]
      change b < likelihoodAverage low n x
      rw [← hsame]
      exact hx
  exact (measureReal_mono hsubset).trans
    ((measureReal_union_le _ _).trans (add_le_add hunion hlowmk))


/-- The expected norm of a genuinely square-integrable vector is bounded by its energy. -/
theorem integral_norm_le_sqrt_energy [IsProbabilityMeasure ρ] {m : ℕ}
    {f : α → EuclideanSpace ℝ (Fin m)} (hf : MemLp f 2 ρ) :
    (∫ y, ‖f y‖ ∂ρ) ≤ Real.sqrt (∫ y, ‖f y‖ ^ 2 ∂ρ) := by
  apply Real.le_sqrt_of_sq_le
  have h := variance_nonneg (fun y => ‖f y‖) ρ
  rw [variance_eq_sub hf.norm] at h
  exact sub_nonneg.mp h

set_option maxHeartbeats 1000000 in
/-- Truncated independent fluctuations have their actual dimension-free first-moment bound. -/
theorem integral_norm_centered_average_le [IsProbabilityMeasure ρ] {m : ℕ}
    {f : α → EuclideanSpace ℝ (Fin m)} (hf : Measurable f) (C : ℝ)
    (hC : ∀ y, ‖f y‖ ≤ C) {n : ℕ} (hn : 0 < n) :
    (∫ x : Fin n → α, ‖(n : ℝ)⁻¹ • ∑ i, (f (x i) - ∫ y, f y ∂ρ)‖ ∂iidLaw ρ n) ≤
      Real.sqrt ((∫ y, ‖f y‖ ^ 2 ∂ρ) / n) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hLp : MemLp f 2 ρ := Dense.bounded_vector_memLp_two ρ hf C hC
  have hterms (i : Fin n) :
      MemLp (fun x : Fin n → α => f (x i) - ∫ y, f y ∂ρ) 2 (iidLaw ρ n) :=
    ((hLp.sub (memLp_const _)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => ρ) i))
  have havg : MemLp (fun x : Fin n → α =>
      (n : ℝ)⁻¹ • ∑ i, (f (x i) - ∫ y, f y ∂ρ)) 2 (iidLaw ρ n) :=
    (memLp_finsetSum Finset.univ (fun i _ => hterms i)).const_smul ((n : ℝ)⁻¹)
  have henergy := Dense.independent_centered_sum_energy_le ρ
    (F := fun _ : Fin n => f) (fun _ => hf) (fun _ => C) (fun _ => hC)
  have henergy' : (∫ x : Fin n → α, ‖∑ i, (f (x i) - ∫ y, f y ∂ρ)‖ ^ 2
      ∂iidLaw ρ n) ≤ (n : ℝ) * ∫ y, ‖f y‖ ^ 2 ∂ρ := by
    simpa only [iidLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using henergy
  refine (integral_norm_le_sqrt_energy (iidLaw ρ n) havg).trans (Real.sqrt_le_sqrt ?_)
  simp_rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hnR.le, mul_pow]
  rw [integral_const_mul]
  calc
    (n : ℝ)⁻¹ ^ 2 * (∫ x : Fin n → α,
        ‖∑ i, (f (x i) - ∫ y, f y ∂ρ)‖ ^ 2 ∂iidLaw ρ n) ≤
        (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∫ y, ‖f y‖ ^ 2 ∂ρ) :=
      mul_le_mul_of_nonneg_left henergy' (sq_nonneg _)
    _ = (∫ y, ‖f y‖ ^ 2 ∂ρ) / n := by field_simp


/-- Taking the norm after an empirical average cannot enlarge its expected norm. -/
theorem integral_norm_average_le [IsProbabilityMeasure ρ] {m : ℕ}
    {f : α → EuclideanSpace ℝ (Fin m)} (hf : Integrable f ρ) {n : ℕ} (hn : 0 < n) :
    (∫ x : Fin n → α, ‖(n : ℝ)⁻¹ • ∑ i, f (x i)‖ ∂iidLaw ρ n) ≤
      ∫ y, ‖f y‖ ∂ρ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∫ x : Fin n → α, (n : ℝ)⁻¹ • ∑ i, ‖f (x i)‖ ∂iidLaw ρ n := by
      apply integral_mono (integrable_average ρ hf n).norm (integrable_average ρ hf.norm n)
      intro x
      change ‖(n : ℝ)⁻¹ • ∑ i, f (x i)‖ ≤ (n : ℝ)⁻¹ * ∑ i, ‖f (x i)‖
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hnR.le]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hnR.le)
    _ = _ := integral_average ρ hf.norm hn

/-- Centering the actual finite iid average subtracts its actual mean. -/
theorem centered_average_eq {m : ℕ} (f : α → EuclideanSpace ℝ (Fin m))
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) :
    (n : ℝ)⁻¹ • ∑ i, (f (x i) - ∫ y, f y ∂ρ) =
      (n : ℝ)⁻¹ • ∑ i, f (x i) - ∫ y, f y ∂ρ := by
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]

/-- Direct dimension-free vector cutoff under the actual iid product law. -/
theorem weightedAverage_integral_norm_le [IsProbabilityMeasure ρ]
    (hWm : Measurable W) (hW : Integrable W ρ) (hW0 : ∀ y, 0 ≤ W y)
    (hW1 : ∫ y, W y ∂ρ = 1) {m : ℕ}
    {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v)
    (hv1 : ∀ y, ‖v y‖ ≤ 1) (hv0 : ∫ y, v y ∂weightedLaw ρ W = 0)
    {n : ℕ} (hn : 0 < n) {A : ℝ} (hA : 0 < A) :
    (∫ x, ‖weightedAverage W v n x‖ ∂iidLaw ρ n) ≤
      Real.sqrt (A / n) + 2 * (weightedLaw ρ W).real {y | A < W y} := by
  classical
  let T : α → EuclideanSpace ℝ (Fin m) :=
    {y | W y ≤ A}.indicator (fun y => W y • v y)
  let R : α → EuclideanSpace ℝ (Fin m) :=
    {y | A < W y}.indicator (fun y => W y • v y)
  have hTm : Measurable T := (hWm.smul hv).indicator (measurableSet_le hWm measurable_const)
  have hTi : Integrable T ρ :=
    (integrable_weighted_test ρ hW hW0 hv hv1).indicator (measurableSet_le hWm measurable_const)
  have hRi : Integrable R ρ :=
    (integrable_weighted_test ρ hW hW0 hv hv1).indicator (measurableSet_lt measurable_const hWm)
  have hWv (y : α) : ‖W y • v y‖ ≤ W y := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW0 y)]
    simpa using mul_le_mul_of_nonneg_left (hv1 y) (hW0 y)
  have hTA (y : α) : ‖T y‖ ≤ A := by
    by_cases hy : W y ≤ A
    · simpa [T, hy] using (hWv y).trans hy
    · simp [T, hy, hA.le]
  have hTW (y : α) : ‖T y‖ ≤ W y := by
    by_cases hy : W y ≤ A
    · simpa [T, hy] using hWv y
    · simpa [T, hy] using hW0 y
  have hTenergy : (∫ y, ‖T y‖ ^ 2 ∂ρ) ≤ A := by
    calc
      _ ≤ ∫ y, A * W y ∂ρ := by
        apply integral_mono (Dense.bounded_vector_memLp_two ρ hTm A hTA).norm.integrable_sq
          (hW.const_mul A)
        intro y
        simpa only [pow_two] using mul_le_mul (hTA y) (hTW y) (norm_nonneg _) hA.le
      _ = A := by rw [integral_const_mul, hW1, mul_one]
  have hRnorm : (∫ y, ‖R y‖ ∂ρ) ≤ (weightedLaw ρ W).real {y | A < W y} := by
    rw [weightedLaw_real_eq_integral ρ hWm hW0 _ (measurableSet_lt measurable_const hWm)]
    apply integral_mono hRi.norm (hW.indicator (measurableSet_lt measurable_const hWm))
    intro y
    by_cases hy : A < W y
    · simpa [R, hy] using hWv y
    · simp [R, hy]
  have hTR (y : α) : T y + R y = W y • v y := by
    by_cases hy : W y ≤ A
    · simp [T, R, hy, not_lt.mpr hy]
    · simp [T, R, hy, lt_of_not_ge hy]
  have hmean : (∫ y, T y ∂ρ) + ∫ y, R y ∂ρ = 0 := by
    rw [← integral_add hTi hRi]
    simp_rw [hTR]
    rw [← integral_weightedLaw ρ hWm hW0, hv0]
  have hmeanbound : ‖∫ y, T y ∂ρ‖ ≤ (weightedLaw ρ W).real {y | A < W y} := by
    have heq : (∫ y, T y ∂ρ) = -(∫ y, R y ∂ρ) := eq_neg_of_add_eq_zero_left hmean
    rw [heq, norm_neg]
    exact (norm_integral_le_integral_norm _).trans hRnorm
  have hcenter : (∫ x : Fin n → α,
      ‖(n : ℝ)⁻¹ • ∑ i, (T (x i) - ∫ y, T y ∂ρ)‖ ∂iidLaw ρ n) ≤ Real.sqrt (A / n) :=
    (integral_norm_centered_average_le ρ hTm A hTA hn).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hTenergy (Nat.cast_nonneg n)))
  have hRavg : (∫ x : Fin n → α, ‖(n : ℝ)⁻¹ • ∑ i, R (x i)‖ ∂iidLaw ρ n) ≤
      (weightedLaw ρ W).real {y | A < W y} :=
    (integral_norm_average_le ρ hRi hn).trans hRnorm
  have hpoint (x : Fin n → α) :
      ‖weightedAverage W v n x‖ ≤
        ‖(n : ℝ)⁻¹ • ∑ i, (T (x i) - ∫ y, T y ∂ρ)‖ +
        ‖(n : ℝ)⁻¹ • ∑ i, R (x i)‖ + ‖∫ y, T y ∂ρ‖ := by
    have hsplit : weightedAverage W v n x =
        ((n : ℝ)⁻¹ • ∑ i, (T (x i) - ∫ y, T y ∂ρ)) +
          ((n : ℝ)⁻¹ • ∑ i, R (x i)) + ∫ y, T y ∂ρ := by
      rw [centered_average_eq ρ T hn]
      unfold weightedAverage
      simp_rw [← hTR]
      rw [Finset.sum_add_distrib, smul_add]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hcint : Integrable (fun x : Fin n → α =>
      ‖(n : ℝ)⁻¹ • ∑ i, (T (x i) - ∫ y, T y ∂ρ)‖) (iidLaw ρ n) :=
    (integrable_average ρ (hTi.sub (integrable_const _)) n).norm
  have hraint := (integrable_average ρ hRi n).norm
  calc
    _ ≤ ∫ x : Fin n → α,
        ‖(n : ℝ)⁻¹ • ∑ i, (T (x i) - ∫ y, T y ∂ρ)‖ +
          ‖(n : ℝ)⁻¹ • ∑ i, R (x i)‖ + ‖∫ y, T y ∂ρ‖ ∂iidLaw ρ n :=
      integral_mono (integrable_average ρ (integrable_weighted_test ρ hW hW0 hv hv1) n).norm
        ((hcint.add hraint).add (integrable_const _)) hpoint
    _ = (∫ x : Fin n → α, ‖(n : ℝ)⁻¹ • ∑ i, (T (x i) - ∫ y, T y ∂ρ)‖ ∂iidLaw ρ n) +
        (∫ x : Fin n → α, ‖(n : ℝ)⁻¹ • ∑ i, R (x i)‖ ∂iidLaw ρ n) + ‖∫ y, T y ∂ρ‖ := by
      have hfirst := integral_add (hcint.add hraint) (integrable_const ‖∫ y, T y ∂ρ‖)
      have hsecond := integral_add hcint hraint
      calc
        _ = (∫ x : Fin n → α,
          ‖(n : ℝ)⁻¹ • ∑ i, (T (x i) - ∫ y, T y ∂ρ)‖ +
            ‖(n : ℝ)⁻¹ • ∑ i, R (x i)‖ ∂iidLaw ρ n) +
              (∫ _ : Fin n → α, ‖∫ y, T y ∂ρ‖ ∂iidLaw ρ n) := hfirst
        _ = _ := by rw [hsecond]; simp
    _ ≤ Real.sqrt (A / n) + 2 * (weightedLaw ρ W).real {y | A < W y} := by
      linarith


/-- Every empirical likelihood is measurable and genuinely integrable. -/
theorem measurable_likelihoodAverage (hW : Measurable W) (n : ℕ) :
    Measurable (likelihoodAverage W n) := by
  unfold likelihoodAverage
  fun_prop

theorem integrable_likelihoodAverage [IsProbabilityMeasure ρ] (hW : Integrable W ρ) (n : ℕ) :
    Integrable (likelihoodAverage W n) (iidLaw ρ n) :=
  integrable_average ρ hW n

/-- The actual vector empirical average is measurable and genuinely L1. -/
theorem measurable_weightedAverage {m : ℕ} (hW : Measurable W)
    {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v) (n : ℕ) :
    Measurable (weightedAverage W v n) := by
  unfold weightedAverage
  fun_prop

theorem integrable_weightedAverage [IsProbabilityMeasure ρ] {m : ℕ}
    (hW : Integrable W ρ) (hW0 : ∀ y, 0 ≤ W y)
    {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v)
    (hv1 : ∀ y, ‖v y‖ ≤ 1) (n : ℕ) :
    Integrable (weightedAverage W v n) (iidLaw ρ n) :=
  integrable_average ρ (integrable_weighted_test ρ hW hW0 hv hv1) n

/-- The estimator's actual first moment is its target mean. -/
theorem integral_weightedAverage [IsProbabilityMeasure ρ] {m : ℕ}
    (hWm : Measurable W) (hW : Integrable W ρ) (hW0 : ∀ y, 0 ≤ W y)
    {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v)
    (hv1 : ∀ y, ‖v y‖ ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∫ x, weightedAverage W v n x ∂iidLaw ρ n) = ∫ y, v y ∂weightedLaw ρ W := by
  rw [integral_weightedLaw ρ hWm hW0]
  exact integral_average ρ (integrable_weighted_test ρ hW hW0 hv hv1) hn

/-- Below the information cutoff, the actual empirical likelihood is usually small. -/
theorem below_cutoff [IsProbabilityMeasure ρ]
    (hWm : Measurable W) (hW : Integrable W ρ) (hWpos : ∀ y, 0 < W y)
    (hW1 : ∫ y, W y ∂ρ = 1) {n : ℕ} (hn : 0 < n)
    {I w b : ℝ} (hb : 0 < b) (hbelow : Real.log n < I - w) :
    (iidLaw ρ n).real {x | b < likelihoodAverage W n x} ≤
      Real.exp (-w / 2) +
        (weightedLaw ρ W).real {y | Real.log (W y) ≤ I - w / 2} / b := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hevent : {y | W y ≤ Real.exp (I - w / 2)} =
      {y | Real.log (W y) ≤ I - w / 2} := by
    ext y
    exact (Real.log_le_iff_le_exp (hWpos y)).symm
  have hratio : (n : ℝ) / Real.exp (I - w / 2) ≤ Real.exp (-w / 2) := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    calc
      (n : ℝ) ≤ Real.exp (I - w) := (Real.log_lt_iff_lt_exp hnR).mp hbelow |>.le
      _ = Real.exp (-w / 2) * Real.exp (I - w / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have h := likelihoodAverage_probability_le ρ hWm hW (fun y => (hWpos y).le)
    hW1 hn (Real.exp_pos (I - w / 2)) hb
  rw [hevent] at h
  exact h.trans (add_le_add hratio le_rfl)

/-- Above the information cutoff, bounded centered vector tests cancel.
The stronger linear tail term is available because the test is bounded by one. -/
theorem above_cutoff [IsProbabilityMeasure ρ]
    (hWm : Measurable W) (hW : Integrable W ρ) (hWpos : ∀ y, 0 < W y)
    (hW1 : ∫ y, W y ∂ρ = 1) {m : ℕ}
    {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v)
    (hv1 : ∀ y, ‖v y‖ ≤ 1) (hv0 : ∫ y, v y ∂weightedLaw ρ W = 0)
    {n : ℕ} (hn : 0 < n) {I w : ℝ} (habove : I + w < Real.log n) :
    (∫ x, ‖weightedAverage W v n x‖ ∂iidLaw ρ n) ≤
      Real.exp (-w / 4) +
        2 * (weightedLaw ρ W).real {y | I + w / 2 < Real.log (W y)} := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hevent : {y | Real.exp (I + w / 2) < W y} =
      {y | I + w / 2 < Real.log (W y)} := by
    ext y
    exact (Real.lt_log_iff_exp_lt (hWpos y)).symm
  have hratio : Real.exp (I + w / 2) / n ≤ Real.exp (-w / 2) := by
    apply (div_le_iff₀ hnR).mpr
    calc
      Real.exp (I + w / 2) = Real.exp (-w / 2) * Real.exp (I + w) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-w / 2) * n :=
        mul_le_mul_of_nonneg_left ((Real.lt_log_iff_exp_lt hnR).mp habove).le
          (Real.exp_pos _).le
  have hsqrt : Real.sqrt (Real.exp (I + w / 2) / n) ≤ Real.exp (-w / 4) := by
    refine (Real.sqrt_le_sqrt hratio).trans_eq ?_
    rw [← Real.exp_half]
    congr 1
    ring
  have h := weightedAverage_integral_norm_le ρ hWm hW (fun y => (hWpos y).le)
    hW1 hv hv1 hv0 hn (Real.exp_pos (I + w / 2))
  rw [hevent] at h
  exact h.trans (add_le_add hsqrt le_rfl)

/-- The source's square-root-tail formulation, with dimension-free constants one and two. -/
theorem above_cutoff_sqrt_tail [IsProbabilityMeasure ρ]
    (hWm : Measurable W) (hW : Integrable W ρ) (hWpos : ∀ y, 0 < W y)
    (hW1 : ∫ y, W y ∂ρ = 1) {m : ℕ}
    {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v)
    (hv1 : ∀ y, ‖v y‖ ≤ 1) (hv0 : ∫ y, v y ∂weightedLaw ρ W = 0)
    {n : ℕ} (hn : 0 < n) {I w : ℝ} (habove : I + w < Real.log n) :
    (∫ x, ‖weightedAverage W v n x‖ ∂iidLaw ρ n) ≤
      Real.exp (-w / 4) +
        2 * Real.sqrt ((weightedLaw ρ W).real {y | I + w / 2 < Real.log (W y)}) := by
  have := weightedLaw_isProbabilityMeasure ρ hW (fun y => (hWpos y).le) hW1
  have htail : (weightedLaw ρ W).real {y | I + w / 2 < Real.log (W y)} ≤
      Real.sqrt ((weightedLaw ρ W).real {y | I + w / 2 < Real.log (W y)}) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left
        (measureReal_le_one (μ := weightedLaw ρ W)
          (s := {y | I + w / 2 < Real.log (W y)})) measureReal_nonneg
  exact (above_cutoff ρ hWm hW hWpos hW1 hv hv1 hv0 hn habove).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail (by norm_num)))

/-- The below-cutoff statement centered at the actual target information integral. -/
theorem below_information_cutoff [IsProbabilityMeasure ρ]
    (hWm : Measurable W) (hW : Integrable W ρ) (hWpos : ∀ y, 0 < W y)
    (hW1 : ∫ y, W y ∂ρ = 1)
    (hlog : Integrable (fun y => Real.log (W y)) (weightedLaw ρ W))
    {n : ℕ} (hn : 0 < n) {w b : ℝ} (hb : 0 < b)
    (hbelow : Real.log n < informationMean ρ W - w) :
    (iidLaw ρ n).real {x | b < likelihoodAverage W n x} ≤
      Real.exp (-w / 2) + (weightedLaw ρ W).real
        {y | Real.log (W y) ≤ informationMean ρ W - w / 2} / b := by
  have _hgenuine_information := hlog
  exact below_cutoff ρ hWm hW hWpos hW1 hn hb hbelow

/-- The above-cutoff statement centered at the actual target information integral. -/
theorem above_information_cutoff [IsProbabilityMeasure ρ]
    (hWm : Measurable W) (hW : Integrable W ρ) (hWpos : ∀ y, 0 < W y)
    (hW1 : ∫ y, W y ∂ρ = 1)
    (hlog : Integrable (fun y => Real.log (W y)) (weightedLaw ρ W))
    {m : ℕ} {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v)
    (hv1 : ∀ y, ‖v y‖ ≤ 1) (hv0 : ∫ y, v y ∂weightedLaw ρ W = 0)
    {n : ℕ} (hn : 0 < n) {w : ℝ}
    (habove : informationMean ρ W + w < Real.log n) :
    (∫ x, ‖weightedAverage W v n x‖ ∂iidLaw ρ n) ≤
      Real.exp (-w / 4) + 2 * Real.sqrt ((weightedLaw ρ W).real
        {y | informationMean ρ W + w / 2 < Real.log (W y)}) := by
  have _hgenuine_information := hlog
  exact above_cutoff_sqrt_tail ρ hWm hW hWpos hW1 hv hv1 hv0 hn habove

end
end DiffusionLower.SquareRoot.ImportanceCutoff
