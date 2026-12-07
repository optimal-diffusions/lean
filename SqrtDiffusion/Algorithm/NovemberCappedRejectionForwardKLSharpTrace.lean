import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLAttempts
import SqrtDiffusion.Algorithm.NovemberFORSSourcePoissonCut
import Mathlib.Probability.Independence.Integration

/-! A pathwise cost majorant for finite raw FORS. A zero Poisson draw
cannot make any scored query and accepts with probability one, regardless
of past values, of the score field, or the center. Thus each truly paid
row is bounded by a *score-independent* stopped compound Poisson input. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Simulation SqrtDiffusion.Algorithm.Execution
open ScoreProgram
open scoped ENNReal NNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def firstZeroCost : (R : ℕ) → (Fin R → ℕ) → ℕ
  | 0,_ => 0
  | R+1,j => if j 0=0 then 0 else j 0+firstZeroCost R (fun i => j i.succ)

theorem firstZeroCost_measurable (R : ℕ) : Measurable (firstZeroCost R) := by
  induction R with
  | zero => exact measurable_const
  | succ R ih =>
    exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
      measurable_const ((measurable_pi_apply 0).add (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.succ)))

def rowTapeCost {R n : ℕ} (w : Fin R → AttemptTape d n) : ℕ :=
  firstZeroCost R (fun j => (w j).2.1) + 1

theorem rowTapeCost_measurable (d R n : ℕ) : Measurable (rowTapeCost (d:=d) (R:=R) (n:=n)) := by
  exact ((firstZeroCost_measurable R).comp (Measurable.of_eval fun j => (measurable_pi_apply j).snd.fst)).add_const 1

theorem attempts_calls_firstZero (B u τ : ℝ) (n R : ℕ) (g D y : V)
    (w : Fin R → AttemptTape d n) (hw : ∀ i, (w i).2.2.2 ≤ 1) :
    CallsAtMost (firstZeroCost R (fun j => (w j).2.1))
      (attempts B u τ n g D y (List.ofFn fun j => packAttempt (w j))) := by
  induction R with
  | zero => exact .done _ _
  | succ R ih =>
    rw [List.ofFn_succ,attempts,firstZeroCost]
    by_cases hz : (w 0).2.1=0
    · simp [packAttempt,hz,factorProduct,ScoreProgram.bind,hw 0]
      exact .done _ _
    · rw [ite_eq_right hz]
      by_cases hg : (packAttempt (w 0)).poisson ≤ n ∧ (packAttempt (w 0)).poisson ≤ (packAttempt (w 0)).factors.length
      · rw [ite_eq_left hg]
        have hb := factorProduct_bounded B u τ g (g+Real.sqrt τ • (w 0).1) D
          ((List.ofFn fun i => packFactor ((w 0).2.2.1 i)).take (w 0).2.1)
        have hlen : ((List.ofFn fun i => packFactor ((w 0).2.2.1 i)).take (w 0).2.1).length ≤ (w 0).2.1 :=
          by rw [List.length_take]; exact min_le_left _ _
        apply (hb.mono hlen).bind
        intro p
        by_cases hcoin : (packAttempt (w 0)).coin ≤ p
        · rw [ite_eq_left hcoin]; exact .done _ _
        · rw [ite_eq_right hcoin]; exact ih (fun i => w i.succ) (fun i => hw i.succ)
      · rw [ite_eq_right hg]
        exact (ih (fun i => w i.succ) (fun i => hw i.succ)).mono (Nat.le_add_left _ _)

theorem paidFiniteFORS_calls_firstZero {k R n : ℕ} (B uInit : ℝ) (clock : Fin k → ℝ × ℝ)
    (w : FullTape d k R n) (hw : ∀ i j, (w.2 i j).2.2.2 ≤ 1) :
    CallsAtMost (∑ i, rowTapeCost (w.2 i)) (paidFiniteFORS B uInit clock w) := by
  have h (k : ℕ) (clock : Fin k → ℝ×ℝ) (rows : Fin k → Fin R → AttemptTape d n)
      (hc : ∀ i j, (rows i j).2.2.2≤1) (y : V) :
      CallsAtMost (∑ i, rowTapeCost (rows i)) (fullProgram B n y (packRows clock rows)) := by
    induction k generalizing y with
    | zero => exact .done _ _
    | succ k ih =>
      rw [Fin.sum_univ_succ]
      unfold packRows
      rw [List.ofFn_succ,fullProgram]
      have hrow : CallsAtMost (rowTapeCost (rows 0))
          (rowProgram B (clock 0).1 (clock 0).2 n y (List.ofFn fun j=>packAttempt (rows 0 j))) :=
        .call _ _ (fun _ => attempts_calls_firstZero _ _ _ n R _ _ _ (rows 0) (hc 0))
      exact hrow.bind _ (fun x=> ih (fun i => clock i.succ) (fun i => rows i.succ) (fun i j => hc i.succ j) x)
  exact h k clock w.2 hw _

theorem attemptLaw_preserving_count (d n : ℕ) :
    MeasurePreserving (fun w : AttemptTape d n => w.2.1) (attemptLaw d n 1) (poissonMeasure 2) := by
  unfold attemptLaw
  rw [mul_one]
  exact measurePreserving_fst.comp measurePreserving_snd

theorem attemptLaw_coin_good (d n : ℕ) :
    ∀ᵐ w ∂attemptLaw d n 1, w.2.2.2 ≤ (1:ℝ) := by
  have h : ∀ᵐ z ∂uniformCoin, z≤(1:ℝ) := (ae_restrict_mem measurableSet_Icc).mono fun _ hz => hz.2
  have hmap : MeasurePreserving (fun w : AttemptTape d n => w.2.2.2) (attemptLaw d n 1) uniformCoin :=
    measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  exact hmap.quasiMeasurePreserving.ae h

theorem paidFiniteFORS_calls_firstZero_ae (d k R n : ℕ) (uInit : ℝ)
    (clock : Fin k → ℝ × ℝ) :
    ∀ᵐ w ∂fullTapeLaw d k R n 1,
      CallsAtMost (∑ i, rowTapeCost (w.2 i)) (paidFiniteFORS 1 uInit clock w) := by
  let law := attemptLaw d n 1
  let row := Measure.pi (fun _ : Fin R => law)
  have hc : ∀ᵐ a ∂row, ∀ j, (a j).2.2.2≤(1:ℝ) := ae_all_iff.mpr fun j =>
    (measurePreserving_eval (fun _ : Fin R => law) j).quasiMeasurePreserving.ae (attemptLaw_coin_good d n)
  have hd : ∀ᵐ rows ∂Measure.pi (fun _ : Fin k => row), ∀ i j, (rows i j).2.2.2≤(1:ℝ) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin k => row) i).quasiMeasurePreserving.ae hc
  have hfull : ∀ᵐ w ∂fullTapeLaw d k R n 1, ∀ i j, (w.2 i j).2.2.2≤(1:ℝ) :=
    measurePreserving_snd.quasiMeasurePreserving.ae hd
  exact hfull.mono fun w h => paidFiniteFORS_calls_firstZero 1 uInit clock w h

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
