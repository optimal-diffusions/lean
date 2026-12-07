import DiffusionLower.Reduction.FirstQuerySharp
import DiffusionLower.Smoothness.FirstQuerySmooth
import DiffusionLower.Model.RevisedPromises

/-!
# Revised Lemma 2.9: a paid first query in the actual chosen input class

Both literal point witnesses are members of the same class indexing accuracy,
termination and paid count. The comparison follows the real positive-variance
reference execution, with no hard budget or deterministic stop assumption.
-/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower
variable {d : ℕ} {D δ esc : ℝ}

theorem pointField_spatialLipschitzOn
    (hd : 0 < d) (hδ : 0 < δ) {C : ℝ} (hC : 1 ≤ C) (v : Euc d) :
    SpatialLipschitzOn δ (C * d / δ) (pointField v) := by
  intro t ht x y
  have ht0 : 0 < t := hδ.trans_le ht
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (1 : ℝ) ≤ C*d := by nlinarith
  have hle : t⁻¹ ≤ C*d/δ := by
    rw [← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one hδ ht).trans
      (div_le_div_of_nonneg_right h1 hδ.le)
  unfold pointField
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht0.le)]
  have he : (v-x) - (v-y) = -(x-y) := by abel
  rw [he, norm_neg]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

theorem literalSignInput_mem_revisedBothScoresClass
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {C : ℝ} (hC : 1 ≤ C) (s : Bool) :
    literalSignInput (esc := esc) hd hD hδ hδ1 s ∈ revisedBothScoresClass d D δ esc C := by
  refine ⟨⟨isSmoothField_pointField _, pointField_spatialLipschitzOn hd hδ hC _⟩, ?_⟩
  intro t ht x y
  change ‖exactScore (Measure.dirac (literalSignPoint hd δ s)) t x -
    exactScore (Measure.dirac (literalSignPoint hd δ s)) t y‖ ≤ _
  rw [exactScore_dirac (hδ.trans_le ht)]
  exact pointField_spatialLipschitzOn hd hδ hC (literalSignPoint hd δ s) t ht x y

theorem literalSignInput_mem_revisedPointwiseClass
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 ≤ esc) (s : Bool) :
    literalSignInput (esc := esc) hd hD hδ hδ1 s ∈ revisedPointwiseClass d D δ esc := by
  intro t ht x
  change Real.sqrt t *
    ‖pointField (literalSignPoint hd δ s) t x -
      exactScore (Measure.dirac (literalSignPoint hd δ s)) t x‖ ≤ esc
  rw [exactScore_dirac (hδ.trans_le ht)]
  simpa [pointField] using he

variable {Ω : Type*} [MeasurableSpace Ω]
variable (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {S : Set (Input d D δ esc)}

/-- Source constants also work with the slightly larger TV error 3/16.
Only the two genuine point inputs are needed in the chosen class. -/
theorem revised_first_query_tv_three_sixteenths
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmem : ∀ s, literalSignInput (esc := esc) hd hD hδ hδ1 s ∈ S)
    (hterm : positiveTerminatesOn A μ S)
    (hTV : ∀ I : S, totalVariationDistance I.val.target (positiveOutput A μ I.val) ≤ 3/16) :
    ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S := by
  classical
  let I : Bool → S := fun s => ⟨literalSignInput hd hD hδ hδ1 s, hmem s⟩
  let ref : PositiveQuery d → Euc d := (I true).val.positiveOracle
  let hid : Bool → PositiveQuery d → Euc d := fun s => (I s).val.positiveOracle
  let W : Bool → Set (PositiveQuery d) := fun s => {q | hid s q ≠ ref q}
  by_contra hcon
  rw [not_le] at hcon
  let qq := (positiveCountOn A μ S).toReal
  have hqq0 : 0 ≤ qq := ENNReal.toReal_nonneg
  have hqq : qq < 1 / 4 := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hcon
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hucount : positiveCountOn A μ S = ENNReal.ofReal qq :=
    (ENNReal.ofReal_toReal hcon.ne_top).symm
  have hW : ∀ s, MeasurableSet (W s) := fun s =>
    (measurableSet_eq_fun (I s).val.measurable_positiveOracle
      (I true).val.measurable_positiveOracle).compl
  have hagree : ∀ s, ∀ q ∉ W s, hid s q = ref q := by
    intro s q hq
    simpa [W] using hq
  have hρ : ∀ q : PositiveQuery d, uniformBool {s | q ∈ W s} ≤ ENNReal.ofReal (1/2) := by
    intro q
    refine uniformBool_le_half (b := false) ?_
    intro s hs
    cases s with
    | false => rfl
    | true => exact ((hs : hid true q ≠ ref q) rfl).elim
  have hu : ∀ y : Euc d, uniformBool {s | y ∈ literalSignEvent hd s} ≤ ENNReal.ofReal (1/2) := by
    intro y
    by_cases hy : y ∈ literalSignEvent hd true
    · refine uniformBool_le_half (b := true) ?_
      intro s hs
      cases s with
      | true => rfl
      | false => exact absurd ⟨hy, hs⟩ (literalSignEvent_disjoint hd y)
    · refine uniformBool_le_half (b := false) ?_
      intro s hs
      cases s with
      | false => rfl
      | true => exact absurd hs hy
  have hcount : A.expectedCount ref μ ≤ ENNReal.ofReal qq := by
    rw [← hucount]
    exact positive_expectedCount_le_countOn A μ S (I true)
  have hbound : ENNReal.ofReal (1/2) * A.expectedCount ref μ + ENNReal.ofReal (1/2) ≤
      ENNReal.ofReal (qq/2 + 1/2) := by
    calc
      _ ≤ ENNReal.ofReal (1/2) * ENNReal.ofReal qq + ENNReal.ofReal (1/2) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith)
          (by norm_num)]
        ring_nf
  obtain ⟨s, hs⟩ := A.reference_tv (ν := uniformBool)
    (I true).val.measurable_positiveOracle
    (measurable_boolFamily _ fun s => (I s).val.measurable_positiveOracle)
    (measurableSet_boolGraph W hW)
    (measurableSet_boolGraph (literalSignEvent hd) (measurableSet_literalSignEvent hd))
    hagree hρ hu (hterm (I true)) (fun s => (I s).val.target)
    (b := qq/2 + 1/2) (by linarith) (fun s => (target_literalSignEvent hd hδ s).symm.le) hbound
  have hgap : TwoGaussians.normalCDF 1 - (qq/2 + 1/2) ≤ 3/16 := hs.trans (hTV (I s))
  linarith [TwoGaussians.normalCDF_one_gt_thirteen_sixteenths]

theorem revised_first_query_tv
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmem : ∀ s, literalSignInput (esc := esc) hd hD hδ hδ1 s ∈ S)
    (hterm : positiveTerminatesOn A μ S)
    (hTV : positiveTVOn A μ S ≤ 1/8) :
    ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S :=
  revised_first_query_tv_three_sixteenths A μ hd hD hδ hδ1 hmem hterm
    (fun I => (positive_tv_le_on A μ S I).trans (hTV.trans (by norm_num)))

theorem revised_first_query_kl
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmem : ∀ s, literalSignInput (esc := esc) hd hD hδ hδ1 s ∈ S)
    (hterm : positiveTerminatesOn A μ S)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ Real.sqrt 2 / 8)
    (hKL : positiveForwardKLOn A μ S ≤ ENNReal.ofReal (ε^2) ∨
      positiveReverseKLOn A μ S ≤ ENNReal.ofReal (ε^2)) :
    ENNReal.ofReal (1/4) ≤ positiveCountOn A μ S := by
  refine revised_first_query_tv_three_sixteenths A μ hd hD hδ hδ1 hmem hterm (fun I => ?_)
  have hTV : totalVariationDistance I.val.target (positiveOutput A μ I.val) ≤ ε := by
    rcases hKL with hf | hr
    · simpa [Real.sqrt_sq he] using totalVariationDistance_le_sqrt_of_klDiv_le
        I.val.target (positiveOutput A μ I.val) (ε^2) (sq_nonneg ε)
        ((positive_forwardKL_le_on A μ S I).trans hf)
    · rw [totalVariationDistance_comm]
      simpa [Real.sqrt_sq he] using totalVariationDistance_le_sqrt_of_klDiv_le
        (positiveOutput A μ I.val) I.val.target (ε^2) (sq_nonneg ε)
        ((positive_reverseKL_le_on A μ S I).trans hr)
  have h : Real.sqrt 2 < (3 : ℝ) / 2 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

end DiffusionLower
