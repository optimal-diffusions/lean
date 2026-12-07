import SqrtDiffusion.Algorithm.Execution.CoarsePicardHistory
import SqrtDiffusion.Algorithm.Execution.FinePicardCanonical

/-! # Earlier-seed invariance and exact Euler-row boundary recovery -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
variable {ι H : Type*} [Fintype ι] {J : ℕ}

omit [Fintype ι] in
theorem finePicardRow_zero_eq (r : FineEulerRecord H J ι) : finePicardRow 0 r = fineFirstRow r := by
  simp only [finePicardRow, fineFirstRow, Nat.zero_mul, Nat.add_zero]

omit [Fintype ι] in
theorem finePicardRawEvent_zero_eq (j : Fin (J-1)) (r : FineEulerRecord H J ι) :
    finePicardRawEvent 0 j r = fineFirstRawEvent j r := by
  simp only [finePicardRawEvent, fineFirstRawEvent, Nat.zero_mul, Nat.add_zero]

omit [Fintype ι] in
theorem coarsePicardRawEvent_zero_eq (i j : Fin J) (r : CoarseEulerRecord H J ι) :
    coarsePicardRawEvent 0 i j r = coarseFirstRawEvent i j r := by
  simp only [coarsePicardRawEvent, coarseFirstRawEvent, Nat.zero_mul, Nat.add_zero]

variable (hJ : 2 ≤ J) (s h Cstar eps L ell : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem coarsePicardReach_seed_congr
    (gs' : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)
    (k : ℕ) (w : H) (he : ∀ i : Fin J, i.val < k → gs w i = gs' w i) :
    coarsePicardReach k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) ↔
      coarsePicardReach k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs' w) := by
  rw [coarsePicardReach_actual_iff, coarsePicardReach_actual_iff]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [coarsePotentialRoundRecord, he i hi]

theorem coarsePicardReach_zero_iff (w : H) :
    coarsePicardReach 0 (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) ↔
      (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1.isReady = true := by
  rw [coarsePicardReach_actual_iff, coarseScoreRecord_prefix]
  simp [show 0<J by omega]

theorem coarsePicardRow_zero_eq (w : H) :
    coarsePicardRow 0 (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) =
      coarseFirstRow (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) := by
  have he := coarsePicardReach_zero_iff hJ s h Cstar eps L ell score z g0 g1 gs w
  by_cases hp : (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1.isReady = true
  · have hr : 0 < (coarsePicardRecords (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)).length := he.mpr hp
    simp only [coarsePicardRow, coarseFirstRow, ite_eq_left hr, ite_eq_left hp, Nat.zero_mul, Nat.add_zero]
  · have hr : ¬ 0 < (coarsePicardRecords (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w)).length := fun hr => hp (he.mp hr)
    simp only [coarsePicardRow, coarseFirstRow, ite_eq_right hr, ite_eq_right hp]

theorem coarsePicardRow_prefix_rejected (k : ℕ) (w : H)
    (hp : (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w).2.1.1.isReady = false) :
    coarsePicardRow k (coarseScoreRecord hJ s h Cstar eps L ell score z g0 g1 gs w) = [] := by
  apply coarsePicardRow_absent
  intro hk
  have ha := (coarsePicardReach_actual_iff hJ s h Cstar eps L ell score z g0 g1 gs k w).mp hk
  rw [coarseScoreRecord_prefix] at hp
  rw [hp] at ha
  exact Bool.false_ne_true ha.2.1

end SqrtDiffusion.Algorithm.Execution
