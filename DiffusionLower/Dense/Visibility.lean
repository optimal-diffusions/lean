import DiffusionLower.Dense.MeanLoss
import DiffusionLower.Dense.ScalarChebyshev
import DiffusionLower.Dense.WeightVisibility
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Actual loss-gate and revealing visibility

Source: `main_lower.tex`, proof of `lem:dense-oracle`. Numerical helpers below
preserve the real-exponent source mass cutoff. Actual analytic estimates are
consumed as proved theorems, never as assumptions of the actual conclusions.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

namespace DiffusionLower.Dense

/-- The source lower mass cutoff supplies the precise exponential factor. -/
theorem dense_mass_cutoff_sq_mul_pow {m : ℕ} {beta : ℝ}
    (hbeta : (2 : ℝ) ^ (-(m : ℝ) / 4) ≤ beta) :
    (2 : ℝ) ^ ((m : ℝ) / 2) ≤ beta ^ 2 * (2 : ℝ) ^ m := by
  have hc : 0 < (2 : ℝ) ^ (-(m : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have he : ((2 : ℝ) ^ (-(m : ℝ) / 4)) ^ 2 * (2 : ℝ) ^ m =
      (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(m : ℝ) / 4)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast 2 m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  rw [← he]
  apply mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (sq_le_sq₀ hc.le (hc.le.trans hbeta)).mpr hbeta

/-- An explicit dimension condition implies the desired inverse-square tail factor. -/
theorem dense_tail_fraction_le {m : ℕ} {A0 beta K V : ℝ}
    (hA0 : 0 < A0) (hbeta : 0 < beta) (hK : 0 < K)
    (hsize : 16 * V * (m : ℝ) ^ 2 ≤ A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m) :
    16 * V * (m : ℝ) ^ 2 / (A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m * K ^ 2) ≤
      1 / K ^ 2 := by
  apply (div_le_iff₀ (by positivity : 0 < A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m * K ^ 2)).mpr
  convert hsize using 1
  field_simp

/-- The numerical dimension condition eventually holds, uniformly in the other parameters. -/
theorem exists_dense_visibility_dimension {t0 Astar : ℝ} (ht0 : 0 < t0) (hA : 0 < Astar) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
      16 * (216 / t0) ^ 2 * (m : ℝ) ^ 2 ≤ Astar ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
  let C : ℝ := 16 * (216 / t0) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : 0 < Real.log 2 / 2 := by positivity
  have hc : 0 < Astar ^ 2 / C := div_pos (sq_pos_of_pos hA) hC
  have he := (isLittleO_pow_exp_pos_mul_atTop 2 hb).bound hc
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually he
  obtain ⟨m0, hM⟩ := Filter.eventually_atTop.mp hn
  refine ⟨m0, fun m hm => ?_⟩
  have h : (m : ℝ) ^ 2 ≤ Astar ^ 2 / C * Real.exp ((Real.log 2 / 2) * m) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (m : ℝ)), abs_of_pos (Real.exp_pos _)]
      using hM m hm
  have hexp : Real.exp ((Real.log 2 / 2) * m) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hexp] at h
  calc
    _ = C * (m : ℝ) ^ 2 := rfl
    _ ≤ C * (Astar ^ 2 / C * (2 : ℝ) ^ ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left h hC.le
    _ = _ := by field_simp


/-- The physical budget gives the source tail expression without dropping a mass factor. -/
theorem dense_budget_tail_identity {m : ℕ} (hm : 1 ≤ m) {A0 beta K V : ℝ}
    (hA0 : 0 < A0) (hbeta : 0 < beta) (hK : 0 < K) :
    16 * (V * beta ^ 2 / (2 : ℝ) ^ m) / (budget m A0 beta K) ^ 2 =
      16 * V * (m : ℝ) ^ 2 / (A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m * K ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold budget
  field_simp [hm0, hA0.ne', hbeta.ne', hK.ne']

/-- The exact source mass cutoff and an absolute lower budget constant imply
its explicit numerical size condition. -/
theorem dense_size_condition_of_cutoff {m : ℕ} {t0 Astar A0 beta : ℝ}
    (hAstar : 0 < Astar) (hA : Astar ≤ A0)
    (hbeta : (2 : ℝ) ^ (-(m : ℝ) / 4) ≤ beta)
    (hsize : 16 * (216 / t0) ^ 2 * (m : ℝ) ^ 2 ≤
      Astar ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2)) :
    16 * (216 / t0) ^ 2 * (m : ℝ) ^ 2 ≤ A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m := by
  have hAsq : Astar ^ 2 ≤ A0 ^ 2 :=
    (sq_le_sq₀ hAstar.le (hAstar.le.trans hA)).mpr hA
  apply hsize.trans
  calc
    _ ≤ A0 ^ 2 * (beta ^ 2 * (2 : ℝ) ^ m) :=
      mul_le_mul hAsq (dense_mass_cutoff_sq_mul_pow hbeta) (by positivity) (sq_nonneg A0)
    _ = _ := by ring

/-- The two actual visibility terms combine with the source constant `3/K`. -/
theorem dense_visibility_sum_le {K : ℝ} (hK : 1 ≤ K) : 2 / K + 1 / K ^ 2 ≤ 3 / K := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  apply (le_div_iff₀ hK0).mpr
  field_simp
  nlinarith


/-- The eventual numeric threshold is uniform in every larger budget and every
source-admissible mass; it depends only on the fixed physical cutoff. -/
theorem exists_dense_size_condition {t0 Astar : ℝ} (ht0 : 0 < t0) (hA : 0 < Astar) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m → ∀ A0 beta : ℝ,
      Astar ≤ A0 → (2 : ℝ) ^ (-(m : ℝ) / 4) ≤ beta →
        16 * (216 / t0) ^ 2 * (m : ℝ) ^ 2 ≤ A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m := by
  obtain ⟨n0, hn⟩ := exists_dense_visibility_dimension ht0 hA
  refine ⟨max 1 n0, le_max_left _ _, fun m hm A0 beta hA0 hbeta => ?_⟩
  exact dense_size_condition_of_cutoff hA hA0 hbeta (hn m ((le_max_right _ _).trans hm))

/-- A fixed-query revealing event is measurable under the literal book law. -/
theorem measurableSet_book_revealingSet {m : ℕ} (hm : 1 ≤ m)
    (beta K t0 E : ℝ) (q : Query m) :
    MeasurableSet {C : Book m | q ∈ revealingSet C beta K t0 E} :=
  (measurableSet_joint_revealingSet hm beta K t0 E).preimage
    (measurable_id.prodMk measurable_const)

/-- Nonpositive-time queries belong to no actual revealing set. -/
theorem bookLaw_revealingSet_of_nonpos {m : ℕ} (beta K t0 E : ℝ) {q : Query m}
    (hq : q.1 ≤ 0) : bookLaw m {C : Book m | q ∈ revealingSet C beta K t0 E} = 0 := by
  have he : {C : Book m | q ∈ revealingSet C beta K t0 E} = ∅ := by
    ext C
    simp only [Set.mem_ofPred_eq, revealingSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hpos
    exact (not_lt.mpr hq hpos).elim
  rw [he, measure_empty]

/-- Positive-time revealing is exactly the union of the two actual events. -/
theorem revealingSet_section_of_pos {m : ℕ} (beta K t0 E : ℝ) {t : ℝ}
    (ht : 0 < t) (x : Euc m) :
    {C : Book m | (t, x) ∈ revealingSet C beta K t0 E} =
      {C : Book m | ∃ ij : WordIndex m, K < likelihoodWeight C t x ij} ∪
      {C : Book m | E / 2 < loss C beta K t0 t} := by
  ext C
  simp only [revealingSet, Set.mem_ofPred_eq, ht, true_and, Set.mem_union]


/-- The named absolute lower bound for the source budget constant. -/
noncomputable def visibilityBudgetConstant : ℝ := 4 * meanLossConstant

theorem visibilityBudgetConstant_pos : 0 < visibilityBudgetConstant :=
  mul_pos (by norm_num) meanLossConstant_pos

/-- The actual proved mean fits in one quarter of the actual source budget. -/
theorem mean_loss_le_budget_quarter {m : ℕ} (hm : 1 ≤ m)
    {beta K t0 t A0 : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 1 ≤ K) (ht0 : 0 < t0) (ht : 0 < t)
    (hA : visibilityBudgetConstant ≤ A0) :
    (∫ C : Book m, loss C beta K t0 t ∂bookLaw m) ≤ budget m A0 beta K / 4 := by
  apply (mean_loss_le hm hbeta hbeta' hK ht0 ht).trans
  have hcoef : meanLossConstant ≤ A0 / 4 := by
    change 4 * meanLossConstant ≤ A0 at hA
    linarith
  have hscaled := mul_le_mul_of_nonneg_right hcoef
    (show 0 ≤ beta ^ 2 * K / (m : ℝ) by positivity)
  unfold budget
  convert hscaled using 1 <;> ring

/-- Actual loss-gate tail from the proved actual mean and variance, with its exact coefficient. -/
theorem loss_gate_tail_le {m : ℕ} (hm : 1 ≤ m)
    {beta K t0 t A0 : ℝ} (hbeta : 0 < beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 1 ≤ K) (ht0 : 0 < t0) (ht : 0 < t)
    (hA : visibilityBudgetConstant ≤ A0) :
    bookLaw m {C : Book m | budget m A0 beta K / 2 < loss C beta K t0 t} ≤
      ENNReal.ofReal (16 * (216 / t0) ^ 2 * (m : ℝ) ^ 2 /
        (A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m * K ^ 2)) := by
  have := isProbabilityMeasure_bookLaw hm
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hA0 : 0 < A0 := visibilityBudgetConstant_pos.trans_le hA
  let B : ℝ := (omega m beta) ^ 2 / (t + t0) *
    (2 * (Fintype.card (WordIndex m) * (2 * K) * (6 * Real.sqrt m)) ^ 2)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB (C : Book m) : |loss C beta K t0 t| ≤ B := by
    rw [abs_of_nonneg (loss_nonneg hm C hbeta.le hbeta' K ht0 ht)]
    exact loss_le_uniform hm C hbeta.le hbeta' hK0 ht0 ht
  have hf : Measurable (fun C : Book m => loss C beta K t0 t) :=
    (measurable_loss hm beta K t0).comp (measurable_id.prodMk measurable_const)
  have hmean := mean_loss_le_budget_quarter hm hbeta.le hbeta' hK ht0 ht hA
  have hE := budget_pos hm hA0 hbeta hK0
  have h := measure_loss_gate_le_variance (bookLaw m) hf hB0 hB hE hmean
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hv := variance_loss_le hm hbeta.le hbeta' hK0 ht0 ht
  have hb := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg (budget m A0 beta K))
  exact hb.trans_eq (dense_budget_tail_identity hm hA0 hbeta hK0)

/-- Under the explicit numeric size condition the actual gate reveals with probability at most `K⁻²`. -/
theorem loss_gate_tail_le_of_size_condition {m : ℕ} (hm : 1 ≤ m)
    {beta K t0 t A0 : ℝ} (hbeta : 0 < beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 1 ≤ K) (ht0 : 0 < t0) (ht : 0 < t)
    (hA : visibilityBudgetConstant ≤ A0)
    (hsize : 16 * (216 / t0) ^ 2 * (m : ℝ) ^ 2 ≤ A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m) :
    bookLaw m {C : Book m | budget m A0 beta K / 2 < loss C beta K t0 t} ≤
      ENNReal.ofReal (1 / K ^ 2) := by
  apply (loss_gate_tail_le hm hbeta hbeta' hK ht0 ht hA).trans
  exact ENNReal.ofReal_le_ofReal (dense_tail_fraction_le
    (visibilityBudgetConstant_pos.trans_le hA) hbeta (zero_lt_one.trans_le hK) hsize)

/-- The actual source mass cutoff suffices in every large dimension, with no numerical certificate premise. -/
theorem exists_loss_gate_tail_dimension {t0 : ℝ} (ht0 : 0 < t0) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m → ∀ beta K t A0 : ℝ,
      (2 : ℝ) ^ (-(m : ℝ) / 4) ≤ beta → beta ≤ 1 / 2 → 1 ≤ K → 0 < t →
      visibilityBudgetConstant ≤ A0 →
      bookLaw m {C : Book m | budget m A0 beta K / 2 < loss C beta K t0 t} ≤
        ENNReal.ofReal (1 / K ^ 2) := by
  obtain ⟨m0, hm0, hnum⟩ := exists_dense_size_condition ht0 visibilityBudgetConstant_pos
  refine ⟨m0, hm0, fun m hm beta K t A0 hbeta hbeta' hK ht hA => ?_⟩
  have hb : 0 < beta := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hbeta
  exact loss_gate_tail_le_of_size_condition (hm0.trans hm) hb hbeta' hK ht0 ht hA
    (hnum m hm A0 beta hA hbeta)

/-- Both actual revealing events, including the empty nonpositive-time branch. -/
theorem revealingSet_visibility_of_size_condition {m : ℕ} (hm : 1 ≤ m)
    {beta K t0 A0 : ℝ} (hbeta : 0 < beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 1 ≤ K) (ht0 : 0 < t0) (hA : visibilityBudgetConstant ≤ A0)
    (hsize : 16 * (216 / t0) ^ 2 * (m : ℝ) ^ 2 ≤ A0 ^ 2 * beta ^ 2 * (2 : ℝ) ^ m)
    (q : Query m) :
    bookLaw m {C : Book m | q ∈ revealingSet C beta K t0 (budget m A0 beta K)} ≤
      ENNReal.ofReal (3 / K) := by
  rcases q with ⟨t, x⟩
  by_cases ht : 0 < t
  · rw [revealingSet_section_of_pos beta K t0 (budget m A0 beta K) ht x]
    calc
      _ ≤ bookLaw m {C : Book m | ∃ ij : WordIndex m, K < likelihoodWeight C t x ij} +
          bookLaw m {C : Book m | budget m A0 beta K / 2 < loss C beta K t0 t} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 / K) + ENNReal.ofReal (1 / K ^ 2) :=
        add_le_add (likelihoodWeight_visibility hm (zero_lt_one.trans_le hK) ht x)
          (loss_gate_tail_le_of_size_condition hm hbeta hbeta' hK ht0 ht hA hsize)
      _ = ENNReal.ofReal (2 / K + 1 / K ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2 / K) (by positivity : 0 ≤ 1 / K ^ 2)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (dense_visibility_sum_le hK)
  · rw [bookLaw_revealingSet_of_nonpos beta K t0 (budget m A0 beta K) (le_of_not_gt ht)]
    exact zero_le

/-- Full actual every-query visibility in sufficiently large source-admissible dimensions. -/
theorem revealingSet_visibility {t0 : ℝ} (ht0 : 0 < t0) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m : ℕ, m0 ≤ m → ∀ beta K A0 : ℝ,
      (2 : ℝ) ^ (-(m : ℝ) / 4) ≤ beta → beta ≤ 1 / 2 → 1 ≤ K →
      visibilityBudgetConstant ≤ A0 → ∀ q : Query m,
      bookLaw m {C : Book m | q ∈ revealingSet C beta K t0 (budget m A0 beta K)} ≤
        ENNReal.ofReal (3 / K) := by
  obtain ⟨m0, hm0, hnum⟩ := exists_dense_size_condition ht0 visibilityBudgetConstant_pos
  refine ⟨m0, hm0, fun m hm beta K A0 hbeta hbeta' hK hA q => ?_⟩
  have hb : 0 < beta := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le hbeta
  exact revealingSet_visibility_of_size_condition (hm0.trans hm) hb hbeta' hK ht0 hA
    (hnum m hm A0 beta hA hbeta) q

end DiffusionLower.Dense
