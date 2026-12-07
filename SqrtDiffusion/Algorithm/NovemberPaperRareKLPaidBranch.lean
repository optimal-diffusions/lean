import SqrtDiffusion.Algorithm.NovemberPaperRareKLFallback

/-! The rare branch is sampled before the first score instruction. The
dependent fallback supplier is a genuine score-blind program on its own
seed space; this driver does not postulate equality of its output law. -/
noncomputable section
open MeasureTheory Set InformationTheory
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- A disjoint union draw implements a Bernoulli coin followed by only the
selected branch's seed draw. -/
def paidBranchInput (Q : Measure U) (S : Measure W) (θ : ℝ) : Measure (U ⊕ W) :=
  probabilityMixture (Q.map Sum.inl) (S.map Sum.inr) θ

def paidBranchProgram (P : U → ScoreProgram (Fin d) V) (F : W → ScoreProgram (Fin d) V) :
    U ⊕ W → ScoreProgram (Fin d) V :=
  Sum.elim P F

theorem paidBranchInput_isProbability (Q : Measure U) (S : Measure W)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure S] {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (paidBranchInput Q S θ) := by
  let _ : IsProbabilityMeasure (Q.map (Sum.inl : U → U ⊕ W)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inl.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (S.map (Sum.inr : W → U ⊕ W)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).mpr inferInstance
  exact probabilityMixture_isProbabilityMeasure _ _ θ hθ0 hθ1

theorem paidBranch_map_output
    (Q : Measure U) (S : Measure W) (θ : ℝ) (f : U → V) (g : W → V)
    (hf : Measurable f) (hg : Measurable g) :
    (paidBranchInput Q S θ).map (Sum.elim f g) = probabilityMixture (Q.map f) (S.map g) θ := by
  have h := hf.sumElim hg
  unfold paidBranchInput probabilityMixture
  rw [Measure.map_add _ _ h, Measure.map_smul, Measure.map_smul,
    Measure.map_map h measurable_inl, Measure.map_map h measurable_inr]
  all_goals first | rfl | exact h.aemeasurable

/-- No expectation or measurability hypothesis on the traces is necessary
to bound the outer probability of an expensive run: all such seeds are in
the measurable fallback branch. -/
theorem paidBranch_tail
    (Q : Measure U) (S : Measure W) [IsProbabilityMeasure S] (θ : ℝ)
    (f : U → ℝ) (g : W → ℝ) (k : ℝ) (hf : ∀ u, f u ≤ k) :
    paidBranchInput Q S θ {w | k < Sum.elim f g w} ≤ ENNReal.ofReal θ := by
  have hR : MeasurableSet (Set.range (Sum.inr : W → U ⊕ W)) := measurableSet_range_inr
  have hQL : (Sum.inl : U → U ⊕ W) ⁻¹' Set.range (Sum.inr : W → U ⊕ W) = ∅ := by
    ext u
    simp
  have hSR : (Sum.inr : W → U ⊕ W) ⁻¹' Set.range (Sum.inr : W → U ⊕ W) = univ := by
    ext v
    simp
  have hset : {w | k < Sum.elim f g w} ⊆ Set.range (Sum.inr : W → U ⊕ W) := by
    intro w hw
    cases w with
    | inl u => exact False.elim ((not_lt_of_ge (hf u)) hw)
    | inr v => exact ⟨v,rfl⟩
  refine (measure_mono hset).trans_eq ?_
  simp only [paidBranchInput, probabilityMixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_inl hR, Measure.map_apply measurable_inr hR,
    hQL, hSR, measure_empty, measure_univ, mul_zero, mul_one, zero_add]

theorem paidBranch_lintegral
    (Q : Measure U) (S : Measure W) (θ : ℝ)
    (f : U → ℝ≥0∞) (g : W → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ w, Sum.elim f g w ∂paidBranchInput Q S θ) =
      ENNReal.ofReal (1-θ)*(∫⁻ u, f u ∂Q)+ENNReal.ofReal θ*(∫⁻ v, g v ∂S) := by
  unfold paidBranchInput probabilityMixture
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map (hf.sumElim hg) measurable_inl, lintegral_map (hf.sumElim hg) measurable_inr]
  rfl

end SqrtDiffusion.NovemberGridPadding.SinglePath
