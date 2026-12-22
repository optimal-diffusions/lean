import SqrtDiffusion.CurrentMatching.KernelHistoryLaw
import DiffusionLower.Model.Measurability

/-! The public active-history occupation count is exactly the number of
score evaluations of the compiled private algorithm, also for infinite runs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

theorem stopped_eq_action (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (w : Tape) (n : ℕ) :
    (algorithm F hF q₀ o₀ l).stopped f w n =
      (action F l (fieldState F q₀ l f w n) (w n)).elim (fun _ => true) (fun _ => false) := by
  change (action F l (rawState F n l w ((algorithm F hF q₀ o₀ l).transcript f w n)) (w n)).elim _ _ = _
  rw [rawState_transcript]

theorem active_iff_state (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (w : Tape) (n : ℕ) :
    (algorithm F hF q₀ o₀ l).Active f w n ↔
      fieldState F q₀ l f w (n+1) ∈ Set.range (Sum.inr : History Q R → State Q R O) := by
  let A := algorithm F hF q₀ o₀ l
  have hsucc (k : ℕ) : A.Active f w (k+1) ↔ A.Active f w k ∧ A.stopped f w (k+1) = false := by
    simp only [DiffusionLower.Algorithm.Active]
    constructor
    · intro h; exact ⟨fun j hj => h j (Nat.le_succ_of_le hj),h _ le_rfl⟩
    · rintro ⟨h,hk⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact hk
      · exact h j (Nat.le_of_lt_succ hj)
  induction n with
  | zero =>
    have hz : A.Active f w 0 ↔ A.stopped f w 0 = false := by simp [DiffusionLower.Algorithm.Active]
    rw [hz,stopped_eq_action]
    cases he : F ((l,[]),w 0) <;>
      simp [fieldState,fieldStep,rawStep,action,historyOf,he]
  | succ n ih =>
    change A.Active f w n ↔ _ at ih
    change A.Active f w (n+1) ↔ _
    rw [hsucc,ih,stopped_eq_action]
    have hnext : fieldState F q₀ l f w (n+1+1) =
        fieldStep F q₀ l f (fieldState F q₀ l f w (n+1)) (w (n+1)) := rfl
    rw [hnext]
    cases hs : fieldState F q₀ l f w (n+1) with
    | inl o => simp [fieldStep,rawStep,action]
    | inr h =>
      cases he : F ((l,h),w (n+1)) <;>
        simp [fieldStep,rawStep,action,historyOf,he]

/-- Expected public query count. A query is paid precisely when the next
absorbed state is still an active history; the first stopping action is free. -/
def publicQueryCount (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) : ℝ≥0∞ :=
  ∑' n : ℕ, ((publicStep κ l f ^ (n+1)) (.inr []))
    (Set.range (Sum.inr : History Q R → State Q R O))

theorem queryCount_law (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p)
    (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (hf : Measurable f) :
    (∫⁻ w, (algorithm F hF q₀ o₀ l).queryCount f w ∂tapeLaw) = publicQueryCount κ l f := by
  classical
  let A := algorithm F hF q₀ o₀ l
  have hm (n : ℕ) : Measurable (fun w : Tape => if A.Active f w n then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite (A.measurableSet_active' hf n) measurable_const
  change (∫⁻ w, ∑' n : ℕ, if A.Active f w n then (1 : ℝ≥0∞) else 0 ∂tapeLaw) = _
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  unfold publicQueryCount
  apply tsum_congr
  intro n
  have hmeas : MeasurableSet (Set.range (Sum.inr : History Q R → State Q R O)) := measurableSet_range_inr
  have hstate : Measurable (fun w : Tape => fieldState F q₀ l f w (n+1)) := by
    have hraw := (measurable_rawState F hF (n+1)).comp
      ((measurable_const (a:=l)).prodMk measurable_id |>.prodMk (A.measurable_transcript' hf (n+1)))
    convert hraw using 1
    funext w
    exact (rawState_transcript F hF q₀ o₀ l f w (n+1)).symm
  rw [← fieldState_law κ F hF hrep q₀ l f hf (n+1),Measure.map_apply hstate hmeas]
  have heq : (fun w : Tape => if A.Active f w n then (1 : ℝ≥0∞) else 0) =
      ((fun w => fieldState F q₀ l f w (n+1)) ⁻¹' Set.range Sum.inr).indicator
        (fun _ : Tape => (1 : ℝ≥0∞)) := by
    funext w
    simp only [Set.indicator,Set.mem_preimage]
    change (if (algorithm F hF q₀ o₀ l).Active f w n then (1 : ℝ≥0∞) else 0) = _
    rw [active_iff_state F hF q₀ o₀ l f w n]
  rw [heq,lintegral_indicator (hstate hmeas)]
  simp

end SqrtDiffusion.CurrentMatching.KernelCompiler
