import SqrtDiffusion.Published20261204.AppendixLScalars
import SqrtDiffusion.Algorithm.NovemberPaperRareKLPaidBranch

/-! Appendix L's coin-first actual oracle-program assembly. Main output,
fallback output, and cost are read from the same two literal programs. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Published20261204

variable {d : ℕ} {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem appendixL_branch_output (Q : Measure U) (F : Measure W) (θ : ℝ)
    (main : U → ScoreProgram (Fin d) V) (aux : W → ScoreProgram (Fin d) V)
    (score : ℝ → V → V)
    (hm : Measurable (fun u => (run score (main u)).1))
    (hf : Measurable (fun w => (run score (aux w)).1)) :
    (paidBranchInput Q F θ).map (fun w => (run score (paidBranchProgram main aux w)).1) =
      probabilityMixture (Q.map (fun u => (run score (main u)).1))
        (F.map (fun w => (run score (aux w)).1)) θ := by
  have he : (fun w => (run score (paidBranchProgram main aux w)).1) =
      Sum.elim (fun u => (run score (main u)).1) (fun w => (run score (aux w)).1) := by
    funext w
    cases w <;> rfl
  rw [he]
  exact paidBranch_map_output Q F θ _ _ hm hf

theorem appendixL_branch_query_tail (Q : Measure U) (F : Measure W)
    [IsProbabilityMeasure F] (θ : ℝ)
    (main : U → ScoreProgram (Fin d) V) (aux : W → ScoreProgram (Fin d) V)
    (score : ℝ → V → V) (cap : ℝ) (hm : ∀ u, ((run score (main u)).2.length : ℝ) ≤ cap) :
    paidBranchInput Q F θ
      {w | cap < ((run score (paidBranchProgram main aux w)).2.length : ℝ)} ≤
        ENNReal.ofReal θ := by
  have he : (fun w => ((run score (paidBranchProgram main aux w)).2.length : ℝ)) =
      Sum.elim (fun u => ((run score (main u)).2.length : ℝ))
        (fun w => ((run score (aux w)).2.length : ℝ)) := by
    funext w
    cases w <;> rfl
  change paidBranchInput Q F θ {w | cap < (fun w =>
    ((run score (paidBranchProgram main aux w)).2.length : ℝ)) w} ≤ ENNReal.ofReal θ
  rw [he]
  exact paidBranch_tail Q F θ _ _ cap hm

/-- A measurable upper bound on the actual count of the augmented executable.
It uses the deterministic primary cap, not a bound on the probability of
primary failure. No count-measurability assumption on the primary is needed
for this majorant statement. -/
theorem appendixL_branch_query_majorant (Q : Measure U) (F : Measure W)
    [IsProbabilityMeasure Q] (θ : ℝ)
    (main : U → ScoreProgram (Fin d) V) (aux : W → ScoreProgram (Fin d) V)
    (score : ℝ → V → V) (cap bound : ℝ)
    (hm : ∀ u, ((run score (main u)).2.length : ℝ) ≤ cap)
    (hf : Measurable (fun w => ((run score (aux w)).2.length : ℝ≥0∞)))
    (hF : (∫⁻ w, ((run score (aux w)).2.length : ℝ≥0∞) ∂F) ≤ ENNReal.ofReal bound) :
    ∃ majorant : U ⊕ W → ℝ≥0∞, Measurable majorant ∧
      (∀ w, ((run score (paidBranchProgram main aux w)).2.length : ℝ≥0∞) ≤ majorant w) ∧
      (∫⁻ w, majorant w ∂paidBranchInput Q F θ) ≤
        ENNReal.ofReal (1-θ) * ENNReal.ofReal cap + ENNReal.ofReal θ * ENNReal.ofReal bound := by
  refine ⟨Sum.elim (fun _ : U => ENNReal.ofReal cap)
    (fun w => ((run score (aux w)).2.length : ℝ≥0∞)),
    measurable_const.sumElim hf, ?_, ?_⟩
  · intro w
    cases w with
    | inl u =>
      change ((run score (main u)).2.length : ℝ≥0∞) ≤ ENNReal.ofReal cap
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hm u)
    | inr w => exact le_rfl
  · rw [paidBranch_lintegral Q F θ _ _ measurable_const hf]
    simp only [lintegral_const, measure_univ, mul_one]
    gcongr

/-- The augmented sampler is one common executable for the law and the
probability bound. Branch accuracy and the primary hard cap are hypotheses
from Theorems 1.1 and L.2 rather than properties assigned to opaque laws. -/
theorem appendixL_branch_KL_and_query_tail (Q : Measure U) (F : Measure W)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure F]
    (P : Measure V) [IsProbabilityMeasure P]
    (main : U → ScoreProgram (Fin d) V) (aux : W → ScoreProgram (Fin d) V)
    (score : ℝ → V → V)
    (hm : Measurable (fun u => (run score (main u)).1))
    (hf : Measurable (fun w => (run score (aux w)).1))
    {s η L T acc sc K cap : ℝ} (hs : 1 ≤ s)
    (hη : 0 < η) (hη1 : η ≤ 1) (hL : 1 ≤ L) (hT : T ≤ L) (ha : 0 < acc)
    (ha1 : acc ≤ 1) (hK : 0 ≤ K) (hlog : Real.log (1/appendixLTheta s acc) ≤ 2*L)
    (hH : squaredHellinger P (Q.map (fun u => (run score (main u)).1)) ≤ acc^2+L^6/η*sc^2)
    (hF : klDiv P (F.map (fun w => (run score (aux w)).1)) ≤ ENNReal.ofReal (K*(acc^2+T*sc^2)))
    (hcap : ∀ u, ((run score (main u)).2.length : ℝ) ≤ cap) :
    let θ := appendixLTheta s acc
    let law := paidBranchInput Q F θ
    let program := paidBranchProgram main aux
    IsProbabilityMeasure law ∧
      klDiv P (law.map (fun w => (run score (program w)).1)) ≤
        ENNReal.ofReal ((16+K)*L*(acc^2+L^6/η*sc^2)) ∧
      law {w | cap < ((run score (program w)).2.length : ℝ)} ≤ ENNReal.ofReal (acc^2) := by
  intro θ law program
  obtain ⟨hθ0, hθa, hθh⟩ := appendixLTheta_bounds hs ha ha1
  have hθ1 : θ ≤ 1 := hθh.trans (by norm_num)
  have hθa' : θ ≤ acc^2 := hθa.trans (by nlinarith [sq_nonneg acc])
  refine ⟨paidBranchInput_isProbability Q F hθ0.le hθ1, ?_, ?_⟩
  · change klDiv P ((paidBranchInput Q F θ).map
      (fun w => (run score (paidBranchProgram main aux w)).1)) ≤ _
    rw [appendixL_branch_output Q F θ main aux score hm hf]
    let : IsProbabilityMeasure (Q.map (fun u => (run score (main u)).1)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure (F.map (fun w => (run score (aux w)).1)) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    exact appendixL_rare_KL_of_branch_bounds P _ _ hs hη hη1 hL hT ha ha1 hK hlog hH hF
  · exact (appendixL_branch_query_tail Q F θ main aux score cap hcap).trans
      (ENNReal.ofReal_le_ofReal hθa')

end SqrtDiffusion.Published20261204
