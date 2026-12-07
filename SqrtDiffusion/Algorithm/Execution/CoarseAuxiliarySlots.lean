import SqrtDiffusion.Algorithm.Execution.CoarsePicardRows
import SqrtDiffusion.Algorithm.Execution.ShortCircuitReachedSlices

/-! # Original auxiliary slots in complete coarse records -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ScoreProgram
variable {ι H : Type*} {J : ℕ}

def coarseAuxRecords (k : ℕ) (r : CoarseEulerRecord H J ι) : List (CoarseAuxRecord J ι) :=
  ((coarsePicardRecords r)[k]?.getD (0, false, [])).2.2

def coarseAuxReach (k l : ℕ) (r : CoarseEulerRecord H J ι) : Prop :=
  l < (coarseAuxRecords k r).length

def coarseAuxOffset (J k l : ℕ) : ℕ := 2+2*J+k*coarseRoundAllowance J+J^2+l*(J+1)

def coarseAuxSlice (k l : ℕ) (r : CoarseEulerRecord H J ι) : List (ScoreEvent ι) :=
  if l < (coarseAuxRecords k r).length then
    (r.2.2.drop (coarseAuxOffset J k l)).take (J+1) else []

def coarseAuxBaseEvent (k l : ℕ) (r : CoarseEulerRecord H J ι) : ScoreEvent ι :=
  r.2.2[coarseAuxOffset J k l]?.getD (⟨0,0⟩,0)

def coarseAuxProbeEvent (k l : ℕ) (j : Fin J) (r : CoarseEulerRecord H J ι) : ScoreEvent ι :=
  r.2.2[coarseAuxOffset J k l+1+j.val]?.getD (⟨0,0⟩,0)

theorem coarseAuxReach_row (k l : ℕ) (r : CoarseEulerRecord H J ι)
    (hr : coarseAuxReach k l r) : coarsePicardReach k r := by
  by_contra hn
  change ¬ k < (coarsePicardRecords r).length at hn
  have he : (coarsePicardRecords r)[k]? = none := List.getElem?_eq_none (by omega)
  simp only [coarseAuxReach, coarseAuxRecords, he, Option.getD_none, List.length_nil,
    Nat.not_lt_zero] at hr

theorem coarseAuxRecords_absent (k : ℕ) (r : CoarseEulerRecord H J ι)
    (hr : ¬ coarsePicardReach k r) : coarseAuxRecords k r = [] := by
  unfold coarseAuxRecords
  rw [List.getElem?_eq_none (show (coarsePicardRecords r).length ≤ k from by exact Nat.le_of_not_gt hr)]
  rfl

theorem coarseAuxSlice_absent (k l : ℕ) (r : CoarseEulerRecord H J ι)
    (hr : ¬ coarseAuxReach k l r) : coarseAuxSlice k l r = [] := ite_eq_right hr

section Measurable
variable [MeasurableSpace H]
theorem measurable_coarseAuxRecords (k : ℕ) :
    Measurable (coarseAuxRecords (H := H) (J := J) (ι := ι) k) :=
  ((measurable_finiteList_getD k ((0, false, []) : CoarseRoundRecord J ι)).comp
    measurable_coarsePicardRecords).snd.snd

theorem measurableSet_coarseAuxReach (k l : ℕ) :
    MeasurableSet {r : CoarseEulerRecord H J ι | coarseAuxReach k l r} :=
  (measurable_finiteList_length.comp (measurable_coarseAuxRecords k))
    (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | l<n})

theorem measurable_coarseAuxSlice (k l : ℕ) :
    Measurable (coarseAuxSlice (H := H) (J := J) (ι := ι) k l) :=
  ((measurable_finiteList_take (J+1)).comp
    ((measurable_finiteList_drop (coarseAuxOffset J k l)).comp measurable_snd.snd)).ite
      (measurableSet_coarseAuxReach k l) measurable_const

theorem measurable_coarseAuxBaseEvent (k l : ℕ) :
    Measurable (coarseAuxBaseEvent (H := H) (J := J) (ι := ι) k l) :=
  (measurable_finiteList_getD (coarseAuxOffset J k l) ((⟨0,0⟩,0) : ScoreEvent ι)).comp measurable_snd.snd

theorem measurable_coarseAuxProbeEvent (k l : ℕ) (j : Fin J) :
    Measurable (coarseAuxProbeEvent (H := H) (ι := ι) k l j) :=
  (measurable_finiteList_getD (coarseAuxOffset J k l+1+j.val) ((⟨0,0⟩,0) : ScoreEvent ι)).comp measurable_snd.snd
end Measurable

variable [Fintype ι]
variable (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (eps L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

theorem run_coarseLoop_record_slot (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (previous : CoarseStored J ι) (k : Fin n)
    (hk : k.val < (run score (coarseLoopProgram hJ s h Cstar z m eps L n gs previous)).1.2.2.length) :
    (run score (coarseLoopProgram hJ s h Cstar z m eps L n gs previous)).1.2.2[k.val]? =
      some (coarsePotentialRoundRecord hJ s h Cstar z m eps L score gs previous k) := by
  rw [run_coarseLoop_record_prefix, List.getElem?_take_of_lt hk]
  simp

omit m in
theorem run_coarsePrecorrector_record_slot (ell : ℝ) (g0 g1 : Fin J → EuclideanSpace ℝ ι)
    (gs : Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (k : Fin J)
    (hk : k.val < (run score (coarsePrecorrectorProgram hJ s h Cstar z eps L ell g0 g1 gs)).1.2.2.2.2.length) :
    (run score (coarsePrecorrectorProgram hJ s h Cstar z eps L ell g0 g1 gs)).1.2.2.2.2[k.val]? =
      some (coarsePotentialRoundRecord hJ s h Cstar z (Oracle.normalizedField score s z)
        eps L score gs none k) := by
  have hready := (coarsePrecorrector_row_reached_iff hJ s h Cstar z eps L score ell g0 g1 gs k.val).mp hk
  rw [run_coarsePrecorrectorProgram] at hk ⊢
  dsimp only at hk ⊢
  rw [ite_eq_left hready.2.1, run_coarsePrefix_cache] at hk ⊢
  exact run_coarseLoop_record_slot hJ s h Cstar z (Oracle.normalizedField score s z) eps L score J gs none k hk

end SqrtDiffusion.Algorithm.Execution
