import DiffusionLower.CurrentManuscript.Classes
import DiffusionLower.Reduction.RevisedFirstQuery

/-! The literal exact-score constant query floor on the current all-time
classes, including score tolerance zero and every physical terminal variance.
-/

noncomputable section
open MeasureTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

/-- The witnesses use exact scores at every legal query variance, for every
declared tolerance, including positive tolerances on an exact-only class. -/
theorem literalSignInput_exact {d : ℕ} {D δ esc : ℝ} (hd : 0 < d)
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (b : Bool) :
    ∀ t, 0 < t → ∀ x : Euc d,
      (literalSignInput (esc := esc) hd hD hδ hδ1 b).field t x =
        exactScore (literalSignInput (esc := esc) hd hD hδ hδ1 b).prior t x := by
  intro t ht x
  change pointField (literalSignPoint hd δ b) t x =
    exactScore (Measure.dirac (literalSignPoint hd δ b)) t x
  rw [exactScore_dirac ht]
  rfl

alias constant_query_tv_of_sign_inputs := DiffusionLower.revised_first_query_tv
alias constant_query_kl_of_sign_inputs := DiffusionLower.revised_first_query_kl

/-- Only membership of the two actual exact-score witnesses is needed.
In particular the selected class may itself contain only exact scores. -/
theorem constant_query_hellinger_of_sign_inputs {d : ℕ} {D δ esc : ℝ}
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hmem : ∀ b, literalSignInput (esc := esc) hd hD hδ hδ1 b ∈ S)
    (hterm : positiveTerminatesOn A μ S) (hH : positiveSquaredHellingerOn A μ S ≤ (1 / 8) ^ 2) :
    ENNReal.ofReal (1 / 4) ≤ positiveCountOn A μ S := by
  apply revised_first_query_tv_three_sixteenths A μ hd hD hδ hδ1 hmem hterm
  intro I
  have hdist := (totalVariationDistance_le_sqrt_squaredHellinger I.val.target (positiveOutput A μ I.val)).trans
    (Real.sqrt_le_sqrt ((positive_squaredHellinger_le_on A μ S I).trans hH))
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hdist
  linarith

theorem literalSignInput_allTimePointwise {d : ℕ} {D δ esc : ℝ} (hd : 0 < d)
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (b : Bool) :
    AllTimePointwiseScore (literalSignInput (esc := esc) hd hD hδ hδ1 b) := by
  intro t ht x
  change Real.sqrt t * ‖pointField (literalSignPoint hd δ b) t x -
    exactScore (Measure.dirac (literalSignPoint hd δ b)) t x‖ ≤ esc
  rw [exactScore_dirac ht]
  simp only [pointField, sub_self, norm_zero, mul_zero]
  exact he

theorem literalSignInput_allTimeBoth {d : ℕ} {D δ esc C : ℝ} (hd : 0 < d)
    (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C) (b : Bool) :
    literalSignInput (esc := esc) hd hD hδ hδ1 b ∈ allTimeBothScoresClass d D δ esc C := by
  refine ⟨allTimePointwise_implies_scoreError _ he
    (literalSignInput_allTimePointwise hd hD hδ hδ1 he b), ?_⟩
  intro t ht x y
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hCd : 1 ≤ C * d := by nlinarith
  have hbound : t⁻¹ ≤ C * ((d : ℝ) / t + (d : ℝ) * δ / t ^ 2) := by
    have hh : t⁻¹ ≤ C * d / t := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hCd ht.le
    have hh' : 0 ≤ C * ((d : ℝ) * δ / t ^ 2) := by positivity
    calc
      _ ≤ C * d / t + C * ((d : ℝ) * δ / t ^ 2) := hh.trans (le_add_of_nonneg_right hh')
      _ = _ := by ring
  have hpoint (v : Euc d) : ‖pointField v t x - pointField v t y‖ ≤
      C * ((d : ℝ) / t + (d : ℝ) * δ / t ^ 2) * ‖x - y‖ := by
    unfold pointField
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have heq : (v - x) - (v - y) = -(x - y) := by abel
    rw [heq, norm_neg]
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  change ‖exactScore (Measure.dirac (literalSignPoint hd δ b)) t x -
      exactScore (Measure.dirac (literalSignPoint hd δ b)) t y‖ ≤ _ ∧
    ‖pointField (literalSignPoint hd δ b) t x - pointField (literalSignPoint hd δ b) t y‖ ≤ _
  rw [exactScore_dirac ht]
  exact ⟨hpoint _, hpoint _⟩

theorem constant_query_tv {d : ℕ} {D δ esc C : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hClass : allTimeBothScoresClass d D δ esc C ⊆ S)
    (hterm : positiveTerminatesOn A μ S) (hTV : positiveTVOn A μ S ≤ 1 / 8) :
    ENNReal.ofReal (1 / 4) ≤ positiveCountOn A μ S :=
  revised_first_query_tv A μ hd hD hδ hδ1
    (fun b => hClass (literalSignInput_allTimeBoth hd hD hδ hδ1 he hC b)) hterm hTV

theorem constant_query_hellinger {d : ℕ} {D δ esc C : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hClass : allTimeBothScoresClass d D δ esc C ⊆ S)
    (hterm : positiveTerminatesOn A μ S) (hH : positiveSquaredHellingerOn A μ S ≤ (1 / 8) ^ 2) :
    ENNReal.ofReal (1 / 4) ≤ positiveCountOn A μ S := by
  apply revised_first_query_tv_three_sixteenths A μ hd hD hδ hδ1
    (fun b => hClass (literalSignInput_allTimeBoth hd hD hδ hδ1 he hC b)) hterm
  intro I
  have hdist := (totalVariationDistance_le_sqrt_squaredHellinger I.val.target (positiveOutput A μ I.val)).trans
    (Real.sqrt_le_sqrt ((positive_squaredHellinger_le_on A μ S I).trans hH))
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)] at hdist
  linarith

theorem constant_query_kl {d : ℕ} {D δ esc C ε : ℝ} (hd : 0 < d) (hD : 1 ≤ D)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    (hε : 0 ≤ ε) (hε' : ε ≤ Real.sqrt 2 / 8)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set (Input d D δ esc))
    (hClass : allTimeBothScoresClass d D δ esc C ⊆ S)
    (hterm : positiveTerminatesOn A μ S)
    (hKL : positiveForwardKLOn A μ S ≤ ENNReal.ofReal (ε ^ 2) ∨
      positiveReverseKLOn A μ S ≤ ENNReal.ofReal (ε ^ 2)) :
    ENNReal.ofReal (1 / 4) ≤ positiveCountOn A μ S :=
  revised_first_query_kl A μ hd hD hδ hδ1
    (fun b => hClass (literalSignInput_allTimeBoth hd hD hδ hδ1 he hC b)) hterm hε hε' hKL

end DiffusionLower.CurrentManuscript
