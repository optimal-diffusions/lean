import SqrtDiffusion.CurrentMatching.ExactProductScore
import SqrtDiffusion.CurrentMatching.ExactProductBlocks

/-! The repeated physical block map is a measurable bijection. Exact
block scores therefore assemble to the actual ambient score. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203

def join (n : ℕ) : (J : ℕ) → (Fin J → Euc n) → Euc (dim n J)
  | 0, _ => 0
  | J+1, x => (physicalBlockSplit n (dim n J)).symm (x 0,join n J (Fin.tail x))

theorem measurable_join (n J : ℕ) : Measurable (join n J) := by
  induction J with
  | zero => exact measurable_const
  | succ J ih =>
    exact (physicalBlockSplit n (dim n J)).symm.continuous.measurable.comp
      ((measurable_pi_apply 0).prodMk (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.succ)))

theorem blocks_join (n J : ℕ) (x : Fin J → Euc n) : blocks n J (join n J x) = x := by
  induction J with
  | zero => exact Subsingleton.elim _ _
  | succ J ih =>
    change Fin.cons (physicalBlockSplit n (dim n J) ((physicalBlockSplit n (dim n J)).symm _)).1
      (blocks n J (physicalBlockSplit n (dim n J) ((physicalBlockSplit n (dim n J)).symm _)).2) = x
    erw [(physicalBlockSplit n (dim n J)).apply_symm_apply,ih]
    exact Fin.cons_self_tail x

theorem join_blocks (n J : ℕ) (x : Euc (dim n J)) : join n J (blocks n J x) = x := by
  induction J with
  | zero =>
    change (0 : Euc 0) = x
    exact Subsingleton.elim _ _
  | succ J ih =>
    change (physicalBlockSplit n (dim n J)).symm
      ((physicalBlockSplit n (dim n J) x).1,join n J (blocks n J (physicalBlockSplit n (dim n J) x).2)) = x
    erw [ih]
    exact (physicalBlockSplit n (dim n J)).symm_apply_apply x

theorem blocks_injective (n J : ℕ) : Function.Injective (blocks n J) :=
  Function.HasLeftInverse.injective ⟨join n J,join_blocks n J⟩

theorem score_join {n : ℕ} (P : Measure (Euc n)) [IsProbabilityMeasure P] {R : ℝ}
    (hP : ∀ᵐ x ∂P, ‖x‖^2 ≤ R^2) (J : ℕ) {t : ℝ} (ht : 0<t) (x : Euc (dim n J)) :
    exactScore (prior P J) t x = join n J (fun i => exactScore P t (blocks n J x i)) := by
  apply blocks_injective n J
  rw [blocks_join,score_blocks P hP J ht]

end SqrtDiffusion.CurrentMatching.ExactProduct
