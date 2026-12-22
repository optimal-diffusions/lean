import SqrtDiffusion.CurrentMatching.KernelCountLaw

/-! The stopped public output law and its exact preservation by compilation.
Nonterminating mass remains missing mass, rather than a default output. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

omit [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R] [MeasurableSpace O] in
theorem fieldState_stopped_add (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (q₀ : Q) (l : L) (f : Q → R) (w : Tape) {n : ℕ} {o : O}
    (hn : fieldState F q₀ l f w n = .inl o) (k : ℕ) :
    fieldState F q₀ l f w (n+k) = .inl o := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Nat.add_succ,fieldState,ih,fieldStep_stopped]

theorem stopped_state_output (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (w : Tape) (n : ℕ)
    (hs : (algorithm F hF q₀ o₀ l).stopped f w n = true) :
    fieldState F q₀ l f w (n+1) = Sum.inl
      ((algorithm F hF q₀ o₀ l).out n w ((algorithm F hF q₀ o₀ l).transcript f w n)) := by
  rw [stopped_eq_action] at hs
  have hout : (algorithm F hF q₀ o₀ l).out n w ((algorithm F hF q₀ o₀ l).transcript f w n) =
      (action F l (fieldState F q₀ l f w n) (w n)).elim id (fun _ => o₀) := by
    change (action F l (rawState F n l w ((algorithm F hF q₀ o₀ l).transcript f w n)) (w n)).elim _ _ = _
    rw [rawState_transcript]
  rw [hout,fieldState]
  cases ha : action F l (fieldState F q₀ l f w n) (w n) with
  | inl o => simp [fieldStep,rawStep,ha]
  | inr q => simp [ha] at hs

theorem fieldState_haltTime (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (w : Tape)
    (hh : (algorithm F hF q₀ o₀ l).Halts f w) :
    fieldState F q₀ l f w ((algorithm F hF q₀ o₀ l).haltTime f w+1) =
      .inl ((algorithm F hF q₀ o₀ l).result f w) := by
  apply stopped_state_output
  simp only [DiffusionLower.Algorithm.haltTime, dite_eq_left hh]
  exact Nat.find_spec hh

theorem state_output_iff (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (w : Tape) (s : Set O) :
    (∃ n : ℕ, fieldState F q₀ l f w (n+1) ∈ Sum.inl '' s) ↔
      (algorithm F hF q₀ o₀ l).Halts f w ∧ (algorithm F hF q₀ o₀ l).result f w ∈ s := by
  let A := algorithm F hF q₀ o₀ l
  constructor
  · rintro ⟨n,o,hos,ho⟩
    have hfalse : ¬ A.Active f w n := by
      rw [active_iff_state]
      rw [← ho]
      simp
    have hstop : ∃ j ≤ n, A.stopped f w j = true := by
      simpa only [DiffusionLower.Algorithm.Active,not_forall,not_false_eq_true,
        exists_prop,Bool.not_eq_false] using hfalse
    obtain ⟨j,hjn,hj⟩ := hstop
    have hh : A.Halts f w := ⟨j,hj⟩
    have htime : A.haltTime f w ≤ n := by
      simp only [DiffusionLower.Algorithm.haltTime,dite_eq_left hh]
      exact (Nat.find_le hj).trans hjn
    have hr := fieldState_stopped_add F q₀ l f w (fieldState_haltTime F hF q₀ o₀ l f w hh)
      (n-A.haltTime f w)
    have hn : A.haltTime f w+1+(n-A.haltTime f w) = n+1 := by omega
    rw [hn,← ho] at hr
    exact ⟨hh,Sum.inl.inj hr ▸ hos⟩
  · rintro ⟨hh,hs⟩
    exact ⟨A.haltTime f w,A.result f w,hs,(fieldState_haltTime F hF q₀ o₀ l f w hh).symm⟩

/-- The public stopped-output probabilities, specified only through finite
absorbed-history laws. The supremum excludes every nonterminating run. -/
def publicOutputProbability (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (l : L) (f : Q → R) (s : Set O) : ℝ≥0∞ :=
  ⨆ n : ℕ, ((publicStep κ l f ^ (n+1)) (.inr [])) (Sum.inl '' s)

/-- The actual stopped output subprobability measure. The unrestricted
`Algorithm.result` is intentionally restricted to genuinely halting runs. -/
def stoppedOutputMeasure (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) : Measure O :=
  (tapeLaw.restrict {w | (algorithm F hF q₀ o₀ l).Halts f w}).map
    ((algorithm F hF q₀ o₀ l).result f)

theorem stoppedOutputMeasure_apply (κ : Kernel (L × History Q R) (O ⊕ Q)) [IsMarkovKernel κ]
    (F : ((L × History Q R) × unitInterval) → (O ⊕ Q)) (hF : Measurable F)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => F (p,u)) = κ p)
    (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (hf : Measurable f) (s : Set O)
    (hs : MeasurableSet s) :
    stoppedOutputMeasure F hF q₀ o₀ l f s = publicOutputProbability κ l f s := by
  let A := algorithm F hF q₀ o₀ l
  have hstate (n : ℕ) : Measurable (fun w : Tape => fieldState F q₀ l f w n) := by
    have hraw := (measurable_rawState F hF n).comp
      (((measurable_const (a:=l)).prodMk measurable_id).prodMk (A.measurable_transcript' hf n))
    convert hraw using 1
    funext w
    exact (rawState_transcript F hF q₀ o₀ l f w n).symm
  have himage : MeasurableSet (Sum.inl '' s : Set (State Q R O)) := by
    exact hs.inl_image
  let E : ℕ → Set Tape := fun n => (fun w => fieldState F q₀ l f w (n+1)) ⁻¹' (Sum.inl '' s)
  have hmono : Monotone E := by
    intro i j hij w hw
    obtain ⟨o,hos,ho⟩ := hw
    refine ⟨o,hos,?_⟩
    have hh := fieldState_stopped_add F q₀ l f w ho.symm (j-i)
    have hn : i+1+(j-i) = j+1 := by omega
    rw [hn] at hh
    exact hh.symm
  have hunion : ⋃ n, E n = {w | A.result f w ∈ s} ∩ {w | A.Halts f w} := by
    ext w
    simpa only [E,A,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_preimage,and_comm] using
      state_output_iff F hF q₀ o₀ l f w s
  rw [stoppedOutputMeasure,Measure.map_apply (A.measurable_result' hf) hs,
    Measure.restrict_apply ((A.measurable_result' hf) hs)]
  change tapeLaw ({w | A.result f w ∈ s} ∩ {w | A.Halts f w}) = _
  rw [← hunion,hmono.measure_iUnion]
  unfold publicOutputProbability
  congr 1
  funext n
  rw [← fieldState_law κ F hF hrep q₀ l f hf (n+1),Measure.map_apply (hstate (n+1)) himage]

theorem stoppedOutputMeasure_univ (F : ((L × History Q R) × unitInterval) → (O ⊕ Q))
    (hF : Measurable F) (q₀ : Q) (o₀ : O) (l : L) (f : Q → R) (hf : Measurable f) :
    stoppedOutputMeasure F hF q₀ o₀ l f Set.univ =
      tapeLaw {w | (algorithm F hF q₀ o₀ l).Halts f w} := by
  rw [stoppedOutputMeasure,Measure.map_apply ((algorithm F hF q₀ o₀ l).measurable_result' hf)
    MeasurableSet.univ]
  simp

end SqrtDiffusion.CurrentMatching.KernelCompiler
