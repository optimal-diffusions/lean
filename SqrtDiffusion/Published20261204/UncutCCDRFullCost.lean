import SqrtDiffusion.Published20261204.UncutCCDRChain
import SqrtDiffusion.Published20261204.UncutCCDRRowCost
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLSharpProduct

/-! Sharp query accounting on the same counted uncapped chain. The
independent budget is an explicit function of the raw physical tapes,
not a probability statement about another sampler. -/
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.CCDR
open scoped ENNReal

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

theorem trueUncutRows_callsAtMost (clock : ℕ → ℝ × ℝ)
    (n j : ℕ) (y : V) (w : Fin n → UncutRowTape d) :
    CallsAtMost (∑ i, uncutRowTapeBudget (w i)) (trueUncutRows clock n j y w) := by
  induction n generalizing j y with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,trueUncutRows]
    exact CallsAtMost.done 0 _
  | succ n ih =>
    rw [Fin.sum_univ_succ,trueUncutRows]
    exact (uncutRow_callsAtMost (clock j) y (w 0)).bind _
      (fun y' => ih (j+1) y' (fun i => w i.succ))

theorem trueUncutCountedSampler_raw_cost (d k : ℕ) (uInit : ℝ) (clock : ℕ → ℝ × ℝ)
    (score : ℝ → V[d] → V[d]) (w : TrueUncutTape d k) :
    (ScoreProgram.run score ((trueUncutCountedSampler d k uInit clock).program w)).2.length ≤
      ∑ i, uncutRowTapeBudget (w.2 i) :=
  (trueUncutRows_callsAtMost clock k 0 (Oracle.noiseScale uInit • w.1) w.2).run_length score

theorem trueUncutCountedSampler_expected_cost (d k : ℕ) (uInit : ℝ)
    (clock : ℕ → ℝ × ℝ) (score : ℝ → V[d] → V[d]) :
    let A := trueUncutCountedSampler d k uInit clock
    let : MeasurableSpace A.Tape := A.tapeMeasurable
    (∫⁻ w, ((ScoreProgram.run score (A.program w)).2.length : ℝ≥0∞) ∂A.tapeLaw) ≤
      (k : ℝ≥0∞)*(ENNReal.ofReal (2/poissonPaidRate)+1) := by
  let ν := Measure.pi (fun _ : Fin k => uncutRowTapeLaw d)
  have hp : MeasurePreserving (Prod.snd : TrueUncutTape d k → _) (trueUncutTapeLaw d k) ν :=
    measurePreserving_snd
  let b := fun w : Fin k → UncutRowTape d => ((∑ i, uncutRowTapeBudget (w i)) : ℕ)
  have hb : Measurable (fun w => (b w:ℝ≥0∞)) := by
    unfold b
    have h := uncutRowTapeBudget_measurable (d := d)
    fun_prop
  change (∫⁻ w, ((ScoreProgram.run score ((trueUncutCountedSampler d k uInit clock).program w)).2.length:
    ℝ≥0∞) ∂trueUncutTapeLaw d k) ≤ _
  calc
    _ ≤ ∫⁻ w, (b w.2:ℝ≥0∞) ∂trueUncutTapeLaw d k :=
      lintegral_mono (fun w => by
        change ((ScoreProgram.run score ((trueUncutCountedSampler d k uInit clock).program w)).2.length:ℝ≥0∞) ≤
          ((∑ i, uncutRowTapeBudget (w.2 i):ℕ):ℝ≥0∞)
        exact_mod_cast (trueUncutCountedSampler_raw_cost d k uInit clock score w))
    _ = ∫⁻ w, (b w:ℝ≥0∞) ∂ν := hp.lintegral_comp hb
    _ = (k:ℝ≥0∞)*∫⁻ w, (uncutRowTapeBudget w:ℝ≥0∞) ∂uncutRowTapeLaw d :=
      iidPaidBudget_mean (uncutRowTapeLaw d) uncutRowTapeBudget uncutRowTapeBudget_measurable k
    _ ≤ _ := mul_le_mul_right (uncutRowTapeBudget_mean d) _

theorem trueUncutCountedSampler_query_tail (d k : ℕ) (uInit : ℝ)
    (clock : ℕ → ℝ × ℝ) (score : ℝ → V[d] → V[d]) (t : ℝ) :
    let A := trueUncutCountedSampler d k uInit clock
    A.tapeLaw {w | (sharpRowExpCoeff*(k:ℝ)+t)/poissonPaidRate <
      ((ScoreProgram.run score (A.program w)).2.length:ℝ)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  let ν := Measure.pi (fun _ : Fin k => uncutRowTapeLaw d)
  have hp : MeasurePreserving (Prod.snd : TrueUncutTape d k → _) (trueUncutTapeLaw d k) ν :=
    measurePreserving_snd
  let q := (sharpRowExpCoeff*(k:ℝ)+t)/poissonPaidRate
  let s : Set (Fin k → UncutRowTape d) := {w | q < ((∑ i, uncutRowTapeBudget (w i):ℕ):ℝ)}
  have hs : MeasurableSet s := by
    apply measurableSet_lt measurable_const
    have h := uncutRowTapeBudget_measurable (d := d)
    fun_prop
  change trueUncutTapeLaw d k {w | q <
    ((ScoreProgram.run score ((trueUncutCountedSampler d k uInit clock).program w)).2.length:ℝ)} ≤ _
  calc
    _ ≤ trueUncutTapeLaw d k (Prod.snd ⁻¹' s) := by
      apply measure_mono
      intro w hw
      change q < ((ScoreProgram.run score
        ((trueUncutCountedSampler d k uInit clock).program w)).2.length:ℝ) at hw
      change q < ((∑ i, uncutRowTapeBudget (w.2 i):ℕ):ℝ)
      exact lt_of_lt_of_le hw (by exact_mod_cast
        (trueUncutCountedSampler_raw_cost d k uInit clock score w))
    _ = ν s := by rw [← hp.map_eq,Measure.map_apply hp.measurable hs]
    _ ≤ _ := iidPaidBudget_tail (uncutRowTapeLaw d) uncutRowTapeBudget
      uncutRowTapeBudget_measurable poissonPaidRate_pos (uncutRowTapeBudget_exp d) k t

/-- The exact program's measurable, score-blind upper cost on its own tape. -/
def trueUncutTapeBudget {d k : ℕ} (w : TrueUncutTape d k) : ℕ :=
  ∑ i, uncutRowTapeBudget (w.2 i)

theorem trueUncutTapeBudget_measurable {d k : ℕ} :
    Measurable (trueUncutTapeBudget (d := d) (k := k)) := by
  unfold trueUncutTapeBudget
  exact Finset.measurable_sum _ fun i _ =>
    uncutRowTapeBudget_measurable.comp ((measurable_pi_apply i).comp measurable_snd)

theorem trueUncutTapeBudget_expected (d k : ℕ) :
    (∫⁻ w, (trueUncutTapeBudget w:ℝ≥0∞) ∂trueUncutTapeLaw d k) ≤
      (k:ℝ≥0∞)*(ENNReal.ofReal (2/poissonPaidRate)+1) := by
  let ν := Measure.pi (fun _ : Fin k => uncutRowTapeLaw d)
  have hp : MeasurePreserving (Prod.snd : TrueUncutTape d k → _) (trueUncutTapeLaw d k) ν :=
    measurePreserving_snd
  let f := fun w : Fin k → UncutRowTape d => ((∑ i, uncutRowTapeBudget (w i):ℕ):ℝ≥0∞)
  have hf : Measurable f := by
    unfold f
    have h := uncutRowTapeBudget_measurable (d := d)
    fun_prop
  change (∫⁻ w, f w.2 ∂trueUncutTapeLaw d k) ≤ _
  rw [hp.lintegral_comp hf]
  exact (iidPaidBudget_mean (uncutRowTapeLaw d) uncutRowTapeBudget
    uncutRowTapeBudget_measurable k).le.trans (mul_le_mul_right (uncutRowTapeBudget_mean d) _)

private def QueryVarianceGe (δ : ℝ) {A : Type*} (P : ScoreProgram (Fin d) A) : Prop :=
  ∀ ⦃y tr⦄, Replies P y tr → ∀ e ∈ tr, δ ≤ e.1.variance

private theorem query_done {A : Type*} (δ : ℝ) (x : A) :
    QueryVarianceGe (d := d) δ (.done x) := by
  intro y tr h
  cases h
  simp

private theorem query_call {A : Type*} {δ : ℝ}
    (q : Oracle.ScoreEvaluation (ι := Fin d)) (f : V → ScoreProgram (Fin d) A)
    (hq : δ ≤ q.variance) (hf : ∀ a, QueryVarianceGe δ (f a)) :
    QueryVarianceGe δ (.call q f) := by
  intro y tr h e he
  cases h with
  | call _ _ raw ht =>
    rcases List.mem_cons.mp he with rfl | ht'
    · exact hq
    · exact hf raw ht e ht'

private theorem query_bind {A B : Type*} {δ : ℝ}
    {P : ScoreProgram (Fin d) A} {f : A → ScoreProgram (Fin d) B}
    (hP : QueryVarianceGe δ P) (hf : ∀ a, QueryVarianceGe δ (f a)) :
    QueryVarianceGe δ (P.bind f) := by
  intro y tr h e he
  obtain ⟨a,u,v,hu,hv,rfl⟩ := (replies_bind_iff _ _ _ _).mp h
  rcases List.mem_append.mp he with h|h
  · exact hP hu e h
  · exact hf a hv e h

private theorem query_factorProduct {δ u : ℝ} (hu : δ ≤ Oracle.noiseVariance u)
    (τ : ℝ) (g x D : V) (ws : List (FactorSeed d)) :
    QueryVarianceGe δ (factorProduct 1 u τ g x D ws) := by
  induction ws with
  | nil => exact query_done _ _
  | cons w ws ih =>
    rw [factorProduct]
    have hf : QueryVarianceGe δ (factorProgram 1 u τ g x D w) := by
      unfold factorProgram
      exact query_call _ _ hu (fun _ => query_done _ _)
    exact query_bind hf (fun _ => query_bind ih (fun _ => query_done _ _))

private theorem query_uncutAttempts {δ u : ℝ} (hu : δ ≤ Oracle.noiseVariance u)
    (τ : ℝ) (g D safe : V) (m : ℕ) (w : UncutRowTape d) :
    QueryVarianceGe δ (uncutAttempts u τ g D safe m w) := by
  induction m generalizing w with
  | zero => exact query_done _ _
  | succ m ih =>
    rw [uncutAttempts]
    apply query_bind (query_factorProduct hu _ _ _ _ _)
    intro p
    split
    · exact query_done _ _
    · exact ih _

private theorem query_uncutRows (δ : ℝ) (clock : ℕ → ℝ × ℝ)
    (hclock : ∀ j, δ ≤ Oracle.noiseVariance (clock j).1 ∧
      δ ≤ Oracle.noiseVariance (clock j).2)
    (n j : ℕ) (y : V) (w : Fin n → UncutRowTape d) :
    QueryVarianceGe δ (trueUncutRows clock n j y w) := by
  induction n generalizing j y with
  | zero => exact query_done _ _
  | succ n ih =>
    rw [trueUncutRows]
    apply query_bind _ (fun a => ih (j+1) a (fun l => w l.succ))
    unfold uncutRowProgram
    exact query_call _ _ (hclock j).1 (fun _ => query_uncutAttempts (hclock j).2 _ _ _ _ _ _)

/-- The real raw query transcript cannot use a variance below δ, also
for score replies not generated by a specific oracle. -/
theorem trueUncutCountedSampler_raw_domain (d k : ℕ) (uInit : ℝ)
    (clock : ℕ → ℝ × ℝ) (δ : ℝ)
    (hclock : ∀ j, δ ≤ Oracle.noiseVariance (clock j).1 ∧
      δ ≤ Oracle.noiseVariance (clock j).2)
    (w : TrueUncutTape d k) {y : V[d]} {tr : List (ScoreEvent (Fin d))}
    (h : Replies ((trueUncutCountedSampler d k uInit clock).program w) y tr) :
    ∀ e ∈ tr, δ ≤ e.1.variance :=
  query_uncutRows δ clock hclock k 0 (Oracle.noiseScale uInit • w.1) w.2 h

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
