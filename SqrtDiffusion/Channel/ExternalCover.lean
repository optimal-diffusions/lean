import Mathlib.Topology.MetricSpace.CoveringNumbers

open Set
open scoped NNReal
namespace SqrtDiffusion.Channel

/-- External analogue of Mathlib's internal minimal-cover witness. -/
lemma exists_finite_externalCover {X : Type*} [PseudoEMetricSpace X]
    (ε : ℝ≥0) (A : Set X) (h : Metric.externalCoveringNumber ε A ≠ ⊤) :
    ∃ C : Set X, C.Finite ∧ Metric.IsCover ε A C ∧
      C.encard = Metric.externalCoveringNumber ε A := by
  have : Nonempty {C : Set X // Metric.IsCover ε A C} := ⟨A, Metric.IsCover.rfl⟩
  obtain ⟨C, hC⟩ := ENat.exists_eq_iInf
    (fun C : {C : Set X // Metric.IsCover ε A C} => (C : Set X).encard)
  have heq : (C : Set X).encard = Metric.externalCoveringNumber ε A := by
    rw [hC]
    simp only [iInf_subtype]
    rfl
  exact ⟨C, Set.encard_ne_top_iff.mp (heq ▸ h), C.2, heq⟩

end SqrtDiffusion.Channel
