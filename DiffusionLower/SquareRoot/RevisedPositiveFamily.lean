import DiffusionLower.SquareRoot.RevisedInput
import DiffusionLower.SquareRoot.RevisedAgreement
import DiffusionLower.Reduction.RevisedReferenceExecution

/-! Genuine same-query score agreement after physical dilation, including below delta. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.SquareRoot.Revised

variable {m : ℕ} {δ esc κ w : ℝ}

def rawQuery (δ : ℝ) (q : PositiveQuery m) : Query m :=
  (q.val.1/(Real.sqrt δ)^2,(Real.sqrt δ)⁻¹ • q.val.2)

theorem measurable_rawQuery (δ : ℝ) : Measurable (rawQuery δ : PositiveQuery m → Query m) := by
  have ht : Measurable (fun q : PositiveQuery m => q.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hx : Measurable (fun q : PositiveQuery m => q.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  have hScale : Measurable (fun _ : PositiveQuery m => (Real.sqrt δ)⁻¹) := measurable_const
  exact (ht.div_const _).prodMk (hScale.smul hx)

def physicalRevealingSet (δ esc : ℝ) (h : Hidden m κ w) : Set (PositiveQuery m) :=
  rawQuery δ ⁻¹' hiddenRevealingSet h esc

theorem measurableSet_joint_physicalRevealingSet (hm : 1 ≤ m) (δ esc : ℝ) :
    MeasurableSet {p : Hidden m κ w × PositiveQuery m | p.2 ∈ physicalRevealingSet δ esc p.1} := by
  let F : Hidden m κ w × PositiveQuery m → Hidden m κ w × Query m := fun p => (p.1,rawQuery δ p.2)
  let S : Set (Hidden m κ w × Query m) := {p | p.2 ∈ hiddenRevealingSet p.1 esc}
  change MeasurableSet (F ⁻¹' S)
  have hM : Measurable F := measurable_fst.prodMk ((measurable_rawQuery δ).comp measurable_snd)
  exact hM (measurableSet_joint_hiddenRevealingSet hm esc)

theorem measurable_actualHiddenOracle (hm : 1 ≤ m) (hw : 0 ≤ w) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (he : 0 < esc) :
    Measurable fun p : Hidden m κ w × PositiveQuery m =>
      (hiddenInput hm hw hδ hδ1 he p.1).positiveOracle p.2 := by
  let F : Hidden m κ w × PositiveQuery m → Hidden m κ w × Query m := fun p => (p.1,rawQuery δ p.2)
  have hM : Measurable F := measurable_fst.prodMk ((measurable_rawQuery δ).comp measurable_snd)
  change Measurable fun p => (Real.sqrt δ)⁻¹ • hiddenOracle (F p).1 esc (F p).2.1 (F p).2.2
  have hScale : Measurable (fun _ : Hidden m κ w × PositiveQuery m => (Real.sqrt δ)⁻¹) :=
    measurable_const
  exact hScale.smul ((measurable_hiddenOracle hm esc).comp hM)

theorem actualOracle_eq_of_not_revealing (hm : 1 ≤ m) (hw : 0 ≤ w) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (he : 0 < esc) (h : Hidden m κ w)
    (q : PositiveQuery m) (hq : q ∉ physicalRevealingSet δ esc h) :
    (hiddenInput hm hw hδ hδ1 he h).positiveOracle q =
      (referenceInput hm hδ hδ1 he.le).positiveOracle q := by
  let Q := rawQuery δ q
  have heq := oracle_eq_reference_of_not_mem h.2 he (q:=Q) hq
  change (Real.sqrt δ)⁻¹ • oracle h.2 esc Q.1 Q.2 =
    (Real.sqrt δ)⁻¹ • referenceField m Q.1 Q.2
  exact congrArg (fun u : Euc m => (Real.sqrt δ)⁻¹ • u) heq

theorem actualOracle_eq_at_or_below_half_delta (hm : 1 ≤ m) (hw : 0 ≤ w) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (he : 0 < esc) (h : Hidden m κ w)
    (q : PositiveQuery m) (hq : q.val.1 ≤ δ/2) :
    (hiddenInput hm hw hδ hδ1 he h).positiveOracle q =
      (referenceInput hm hδ hδ1 he.le).positiveOracle q := by
  apply actualOracle_eq_of_not_revealing hm hw hδ hδ1 he h q
  intro hs
  have hlt : (1:ℝ)/2 < q.val.1/(Real.sqrt δ)^2 := hs.1
  rw [Real.sq_sqrt hδ.le,lt_div_iff₀ hδ] at hlt
  linarith

end DiffusionLower.SquareRoot.Revised
