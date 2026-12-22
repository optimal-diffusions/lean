import DiffusionLower.CurrentManuscript.FirstQuery

/-! The same actual sign pair gives a constant query floor at TV tolerance1/4. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower
variable {d : ℕ} {D δ esc : ℝ} {Ω : Type*} [MeasurableSpace Ω]
variable (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d))
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Set (Input d D δ esc)}

theorem constant_query_tv_quarter
    (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmem : ∀ s, literalSignInput (esc := esc) hd hD hδ hδ1 s ∈ S)
    (hterm : positiveTerminatesOn A μ S)
    (hTV : ∀ I : S, totalVariationDistance I.val.target (positiveOutput A μ I.val) ≤ 1/4) :
    ENNReal.ofReal (1/8) ≤ positiveCountOn A μ S := by
  classical
  let I : Bool → S := fun s => ⟨literalSignInput hd hD hδ hδ1 s, hmem s⟩
  let ref : PositiveQuery d → Euc d := (I true).val.positiveOracle
  let hid : Bool → PositiveQuery d → Euc d := fun s => (I s).val.positiveOracle
  let W : Bool → Set (PositiveQuery d) := fun s => {q | hid s q ≠ ref q}
  by_contra hcon
  rw [not_le] at hcon
  let qq := (positiveCountOn A μ S).toReal
  have hqq0 : 0 ≤ qq := ENNReal.toReal_nonneg
  have hqq : qq < 1 / 8 := by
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
  have hgap : TwoGaussians.normalCDF 1 - (qq/2 + 1/2) ≤ 1/4 := hs.trans (hTV (I s))
  linarith [TwoGaussians.normalCDF_one_gt_thirteen_sixteenths]

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
