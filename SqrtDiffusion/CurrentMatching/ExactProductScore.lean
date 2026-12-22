import SqrtDiffusion.CurrentMatching.ExactProductLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! The physical repeated prior has the advertised squared support radius,
and its genuine all-positive-time exact score splits block by block. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203

theorem norm_sq_prior {n : ℕ} (P : Measure (Euc n)) [IsProbabilityMeasure P] {R : ℝ}
    (hP : ∀ᵐ x ∂P, ‖x‖^2 ≤ R^2) (J : ℕ) :
    ∀ᵐ x ∂prior P J, ‖x‖^2 ≤ (J:ℝ)*R^2 := by
  induction J with
  | zero => simp [prior]
  | succ J ih =>
    let e := physicalBlockSplit n (dim n J)
    change ∀ᵐ x ∂(P.prod (prior P J)).map e.symm, ‖x‖^2 ≤ ((J+1:ℕ):ℝ)*R^2
    rw [ae_map_iff e.symm.continuous.measurable.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) measurable_const)).2
    filter_upwards [hP] with x hx
    filter_upwards [ih] with y hy
    have hnorm := physicalBlockSplit_norm_sq (e.symm (x,y))
    change ‖e.symm (x,y)‖^2 = ‖(e (e.symm (x,y))).1‖^2+‖(e (e.symm (x,y))).2‖^2 at hnorm
    rw [e.apply_symm_apply] at hnorm
    push_cast
    nlinarith

theorem memLp_of_norm_sq {n : ℕ} (P : Measure (Euc n)) [IsProbabilityMeasure P] {R : ℝ}
    (hP : ∀ᵐ x ∂P, ‖x‖^2 ≤ R^2) : MemLp id 2 P := by
  apply MemLp.of_bound measurable_id.aestronglyMeasurable |R|
  filter_upwards [hP] with x hx
  change ‖x‖ ≤ |R|
  nlinarith [norm_nonneg x,abs_nonneg R,sq_abs R]

theorem prior_memLp {n : ℕ} (P : Measure (Euc n)) [IsProbabilityMeasure P] {R : ℝ}
    (hP : ∀ᵐ x ∂P, ‖x‖^2 ≤ R^2) (J : ℕ) : MemLp id 2 (prior P J) := by
  apply memLp_of_norm_sq (prior P J) (R:=Real.sqrt ((J:ℝ)*R^2))
  simpa only [Real.sq_sqrt (by positivity : 0 ≤ (J:ℝ)*R^2)] using norm_sq_prior P hP J

theorem score_blocks {n : ℕ} (P : Measure (Euc n)) [IsProbabilityMeasure P] {R : ℝ}
    (hP : ∀ᵐ x ∂P, ‖x‖^2 ≤ R^2) (J : ℕ) {t : ℝ} (ht : 0<t) (x : Euc (dim n J)) :
    blocks n J (exactScore (prior P J) t x) = fun i => exactScore P t (blocks n J x i) := by
  induction J with
  | zero => exact Subsingleton.elim _ _
  | succ J ih =>
    simp only [blocks,prior]
    erw [actual_reference_joined_score P (prior P J) (memLp_of_norm_sq P hP) (prior_memLp P hP J) ht]
    simp only [physical_split_score_join]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (physicalBlockSplit n (dim n J) x).2) j

end SqrtDiffusion.CurrentMatching.ExactProduct
