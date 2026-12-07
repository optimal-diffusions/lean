import DiffusionLower.Backup.ScoreStep

/-!
# Field-free control of the finite CCDR score program

Reviewed contract: `docs/lower/implementation/BACKUP-SCORE-MACHINE-CONTRACT.md`.
All transitions below use private randomness and one already obtained response.
The measurable transcript adapter and execution/count comparison are separate.
-/

noncomputable section
set_option synthInstance.maxSize 256
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace DiffusionLower.Backup

structure ScoreMachineProgram (K : ℕ) where
  params : Fin K → ScoreStepParameters
  clipping : ℝ
  clipping_pos : 0 < clipping
  common_clipping : ∀ k, (params k).clipping = clipping
  initialVariance : ℝ
  initialVariance_pos : 0 < initialVariance
  outputScale : ℝ

def commonScoreParameters (B : ℝ) (hB : 0 < B) : ScoreStepParameters where
  alpha := 1
  bar := 1
  sigmaSq := 1
  eta := 1
  clipping := B
  alpha_pos := by norm_num
  bar_pos := by norm_num
  sigmaSq_pos := by norm_num
  eta_pos := by norm_num
  clipping_pos := hB

theorem scoreCallLaw_eq_of_clipping_eq (d : ℕ) (P Q : ScoreStepParameters)
    (h : P.clipping = Q.clipping) : scoreCallLaw d P = scoreCallLaw d Q := by
  have hr : P.rate = Q.rate := Subtype.ext (by simp only [ScoreStepParameters.rate, h])
  simp only [scoreCallLaw, scoreAttemptLaw, PoissonRejection.attemptLaw, hr]

abbrev ScoreSamplerSeed (d K : ℕ) := Euc d × (Fin K → ScoreCallSeed d)

def scoreSamplerLaw (d : ℕ) {K : ℕ} (S : ScoreMachineProgram K) :
    Measure (ScoreSamplerSeed d K) :=
  (stdGaussian (Euc d)).prod (Measure.pi (fun _ : Fin K =>
    scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos)))

instance (d : ℕ) {K : ℕ} (S : ScoreMachineProgram K) :
    IsProbabilityMeasure (scoreSamplerLaw d S) := by unfold scoreSamplerLaw; infer_instance

theorem commonScoreCallLaw_eq (d : ℕ) {K : ℕ} (S : ScoreMachineProgram K) (k : Fin K) :
    scoreCallLaw d (commonScoreParameters S.clipping S.clipping_pos) =
      scoreCallLaw d (S.params k) :=
  scoreCallLaw_eq_of_clipping_eq d _ _ (S.common_clipping k).symm

/-- Discrete control metadata. The finite row index enforces membership in its batch. -/
structure ScoreRowIndex (K : ℕ) where
  step : Fin K
  attempt : ℕ
  count : ℕ
  row : Fin count

instance (K : ℕ) : MeasurableSpace (ScoreRowIndex K) := ⊤
instance (K : ℕ) : DiscreteMeasurableSpace (ScoreRowIndex K) := ⟨fun _ => trivial⟩

instance (K : ℕ) : Countable (ScoreRowIndex K) := by
  have hi : Function.Injective (fun r : ScoreRowIndex K =>
      (r.step, r.attempt, r.count, r.row.val)) := by
    intro a b h
    cases a
    cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, hr⟩
    congr
    exact Fin.ext hr
  exact hi.countable

/-- Next state, raw cache response, proposal, and partial product. -/
abbrev ScoreRowValues (d : ℕ) := Euc d × (Euc d × (Euc d × ℝ))

/-- Done; pending cache; or pending row with discrete metadata and continuous values. -/
abbrev ScoreMachineControl (d K : ℕ) :=
  Euc d ⊕ ((Fin K × Euc d) ⊕ (ScoreRowIndex K × ScoreRowValues d))

variable {d K : ℕ}

def scoreMachineFinish (S : ScoreMachineProgram K) (k : Fin K) (x : Euc d) :
    ScoreMachineControl d K :=
  if hk : k.val = 0 then Sum.inl (S.outputScale • x)
  else Sum.inr (Sum.inl (⟨k.val-1, by omega⟩, x))

def scoreMachineBegin (S : ScoreMachineProgram K) (seed : ScoreSamplerSeed d K)
    (k : Fin K) (xPlus cache : Euc d) (attempt : ℕ) : ScoreMachineControl d K :=
  let a := seed.2 k attempt
  let x := scoreProposal (d := d) (S.params k) (xPlus,cache) a.1
  if hJ : 0 < a.2.1 then
    Sum.inr (Sum.inr (⟨k,attempt,a.2.1,⟨0,hJ⟩⟩, (xPlus,cache,x,1)))
  else scoreMachineFinish (d := d) S k x

def scoreMachineInitial (S : ScoreMachineProgram K) (seed : ScoreSamplerSeed d K) :
    ScoreMachineControl d K :=
  let x := Real.sqrt S.initialVariance • seed.1
  if hK : 0 < K then Sum.inr (Sum.inl (⟨K-1, by omega⟩,x))
  else Sum.inl (S.outputScale • x)

def scoreMachineQuery (S : ScoreMachineProgram K) (seed : ScoreSamplerSeed d K) :
    ScoreMachineControl d K → Query d
  | Sum.inl _ => (0,0)
  | Sum.inr (Sum.inl (k,xPlus)) => cacheQuery (d := d) (S.params k) xPlus
  | Sum.inr (Sum.inr (i,v)) =>
      rowQuery (d := d) (S.params i.step) (v.1,v.2.1) v.2.2.1
        ((seed.2 i.step i.attempt).2.2.1 i.row.val)

def scoreMachineConsume (S : ScoreMachineProgram K) (seed : ScoreSamplerSeed d K)
    (control : ScoreMachineControl d K) (response : Euc d) : ScoreMachineControl d K :=
  match control with
  | Sum.inl x => Sum.inl x
  | Sum.inr (Sum.inl (k,xPlus)) => scoreMachineBegin (d := d) S seed k xPlus response 0
  | Sum.inr (Sum.inr (i,v)) =>
      let P := S.params i.step
      let a := seed.2 i.step i.attempt
      let weight := rowWeight (d := d) P (v.1,v.2.1) v.2.2.1 (a.2.2.1 i.row.val) response
      let product := v.2.2.2 * ((P.clipping+weight)/(2*P.clipping))
      if hi : i.row.val+1 < i.count then
        Sum.inr (Sum.inr (⟨i.step,i.attempt,i.count,⟨i.row.val+1,hi⟩⟩,
          (v.1,v.2.1,v.2.2.1,product)))
      else if clampCoin a.2.2.2 ≤ product then scoreMachineFinish (d := d) S i.step v.2.2.1
      else scoreMachineBegin (d := d) S seed i.step v.1 v.2.1 (i.attempt+1)

def scoreMachineStopped : ScoreMachineControl d K → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

def scoreMachineOutput : ScoreMachineControl d K → Euc d
  | Sum.inl x => x
  | Sum.inr _ => 0

/-- The control state determined solely by the private seed and a finite response prefix. -/
def scoreMachineState (S : ScoreMachineProgram K) (seed : ScoreSamplerSeed d K) :
    (n : ℕ) → (Fin n → Euc d) → ScoreMachineControl d K
  | 0, _ => scoreMachineInitial (d := d) S seed
  | n+1, r => scoreMachineConsume (d := d) S seed (scoreMachineState S seed n (Fin.init r)) (r (Fin.last n))

@[simp] theorem scoreMachineConsume_done (S : ScoreMachineProgram K)
    (seed : ScoreSamplerSeed d K) (x response : Euc d) :
    scoreMachineConsume (d := d) S seed (Sum.inl x) response = Sum.inl x := rfl

theorem scoreMachineBegin_zero (S : ScoreMachineProgram K) (seed : ScoreSamplerSeed d K)
    (k : Fin K) (xPlus cache : Euc d) (attempt : ℕ)
    (hJ : (seed.2 k attempt).2.1 = 0) :
    scoreMachineBegin (d := d) S seed k xPlus cache attempt = scoreMachineFinish (d := d) S k
      (scoreProposal (d := d) (S.params k) (xPlus,cache) (seed.2 k attempt).1) := by
  simp [scoreMachineBegin, hJ]

theorem scoreMachineQuery_variance_ge (S : ScoreMachineProgram K)
    (seed : ScoreSamplerSeed d K) (delta : ℝ)
    (hcurrent : ∀ k, delta ≤ (S.params k).physicalTime)
    (hnext : ∀ k, delta ≤ (S.params k).physicalTimePlus)
    (control : ScoreMachineControl d K) (hactive : scoreMachineStopped control = false) :
    delta ≤ (scoreMachineQuery (d := d) S seed control).1 := by
  rcases control with x | (⟨k,x⟩ | ⟨i,v⟩)
  · simp [scoreMachineStopped] at hactive
  · exact hnext k
  · exact hcurrent i.step

@[fun_prop] theorem measurable_scoreMachineFinish (S : ScoreMachineProgram K) (k : Fin K) :
    Measurable (scoreMachineFinish (d := d) S k) := by
  unfold scoreMachineFinish
  split <;> fun_prop

@[fun_prop] theorem measurable_scoreMachineInitial (S : ScoreMachineProgram K) :
    Measurable (scoreMachineInitial (d := d) S) := by
  unfold scoreMachineInitial
  split <;> fun_prop

theorem measurable_scoreMachineBegin (S : ScoreMachineProgram K) (k : Fin K) (attempt : ℕ) :
    Measurable (fun p : ScoreSamplerSeed d K × (Euc d × Euc d) =>
      scoreMachineBegin (d := d) S p.1 k p.2.1 p.2.2 attempt) := by
  let F (J : ℕ) (p : ScoreSamplerSeed d K × (Euc d × Euc d)) : ScoreMachineControl d K :=
    let x := scoreProposal (d := d) (S.params k) (p.2.1,p.2.2) (p.1.2 k attempt).1
    if hJ : 0 < J then
      Sum.inr (Sum.inr (⟨k,attempt,J,⟨0,hJ⟩⟩, (p.2.1,p.2.2,x,1)))
    else scoreMachineFinish (d := d) S k x
  have hF (J : ℕ) : Measurable (F J) := by
    have hx : Measurable (fun p : ScoreSamplerSeed d K × (Euc d × Euc d) =>
        scoreProposal (d := d) (S.params k) (p.2.1,p.2.2) (p.1.2 k attempt).1) := by
      unfold scoreProposal scoreCenter
      fun_prop
    unfold F
    split
    · exact measurable_inr.comp (measurable_inr.comp
        (measurable_const.prodMk (measurable_snd.fst.prodMk
          (measurable_snd.snd.prodMk (hx.prodMk measurable_const)))))
    · exact (measurable_scoreMachineFinish (d := d) S k).comp hx
  have hJ : Measurable (fun p : ScoreSamplerSeed d K × (Euc d × Euc d) =>
      (p.1.2 k attempt).2.1) := by fun_prop
  convert measurable_nat_select hJ hF using 1
  funext p
  rfl

private theorem measurable_sum_parameter {A B X Y : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
    (f : A ⊕ B → X → Y)
    (ha : Measurable (fun p : A × X => f (Sum.inl p.1) p.2))
    (hb : Measurable (fun p : B × X => f (Sum.inr p.1) p.2)) :
    Measurable (fun p : (A ⊕ B) × X => f p.1 p.2) := by
  have h := (ha.sumElim hb).comp (MeasurableEquiv.sumProdDistrib A B X).measurable
  convert h using 1
  funext p
  rcases p with ⟨a | b, x⟩ <;> rfl

theorem measurable_scoreMachineQuery (S : ScoreMachineProgram K) :
    Measurable (fun p : ScoreMachineControl d K × ScoreSamplerSeed d K =>
      scoreMachineQuery (d := d) S p.2 p.1) := by
  apply measurable_sum_parameter (fun control seed => scoreMachineQuery (d := d) S seed control)
  · exact measurable_const
  · apply measurable_sum_parameter
      (fun control seed => scoreMachineQuery (d := d) S seed (Sum.inr control))
    · have h : Measurable (fun p : Fin K × (Euc d × ScoreSamplerSeed d K) =>
          cacheQuery (d := d) (S.params p.1) p.2.1) := by
        apply measurable_from_prod_countable_right
        intro k
        exact (measurable_cacheQuery (d := d) (S.params k)).comp measurable_fst
      have hm : Measurable (fun p : (Fin K × Euc d) × ScoreSamplerSeed d K =>
          (p.1.1,(p.1.2,p.2))) := by fun_prop
      exact h.comp hm
    · have h : Measurable (fun p : ScoreRowIndex K × (ScoreRowValues d × ScoreSamplerSeed d K) =>
          rowQuery (d := d) (S.params p.1.step) (p.2.1.1,p.2.1.2.1) p.2.1.2.2.1
            ((p.2.2.2 p.1.step p.1.attempt).2.2.1 p.1.row.val)) := by
        apply measurable_from_prod_countable_right
        intro i
        dsimp only
        unfold rowQuery scoreArc gaussianArc scoreArcTriple scoreCenter arcA arcB arcTheta
        fun_prop
      have hm : Measurable (fun p : (ScoreRowIndex K × ScoreRowValues d) × ScoreSamplerSeed d K =>
          (p.1.1,(p.1.2,p.2))) := by fun_prop
      exact h.comp hm

@[fun_prop] theorem measurable_scoreMachineStopped :
    Measurable (scoreMachineStopped (d := d) (K := K)) := by
  exact measurable_const.sumElim measurable_const

@[fun_prop] theorem measurable_scoreMachineOutput :
    Measurable (scoreMachineOutput (d := d) (K := K)) := by
  exact measurable_id.sumElim measurable_const

theorem measurable_scoreMachineConsume (S : ScoreMachineProgram K) :
    Measurable (fun p : ScoreMachineControl d K × (ScoreSamplerSeed d K × Euc d) =>
      scoreMachineConsume (d := d) S p.2.1 p.1 p.2.2) := by
  apply measurable_sum_parameter
    (fun (control : ScoreMachineControl d K) (q : ScoreSamplerSeed d K × Euc d) =>
      scoreMachineConsume (d := d) S q.1 control q.2)
  · exact measurable_inl.comp measurable_fst
  · apply measurable_sum_parameter
      (fun (control : (Fin K × Euc d) ⊕ (ScoreRowIndex K × ScoreRowValues d))
        (q : ScoreSamplerSeed d K × Euc d) =>
        scoreMachineConsume (d := d) S q.1 (Sum.inr control) q.2)
    · have h : Measurable (fun p : Fin K × (Euc d × (ScoreSamplerSeed d K × Euc d)) =>
          scoreMachineBegin (d := d) S p.2.2.1 p.1 p.2.1 p.2.2.2 0) := by
        apply measurable_from_prod_countable_right
        intro k
        have hm : Measurable (fun p : Euc d × (ScoreSamplerSeed d K × Euc d) =>
            (p.2.1,(p.1,p.2.2))) := by fun_prop
        exact (measurable_scoreMachineBegin (d := d) S k 0).comp hm
      have hm : Measurable (fun p : (Fin K × Euc d) × (ScoreSamplerSeed d K × Euc d) =>
          (p.1.1,(p.1.2,p.2))) := by fun_prop
      exact h.comp hm
    · have h : Measurable (fun p : ScoreRowIndex K ×
          (ScoreRowValues d × (ScoreSamplerSeed d K × Euc d)) =>
          scoreMachineConsume (d := d) S p.2.2.1 (Sum.inr (Sum.inr (p.1,p.2.1))) p.2.2.2) := by
        apply measurable_from_prod_countable_right
        intro i
        dsimp only
        let F (p : ScoreRowValues d × (ScoreSamplerSeed d K × Euc d)) : ℝ :=
          p.1.2.2.2 * (((S.params i.step).clipping + rowWeight (d := d) (S.params i.step)
            (p.1.1,p.1.2.1) p.1.2.2.1 ((p.2.1.2 i.step i.attempt).2.2.1 i.row.val) p.2.2) /
            (2*(S.params i.step).clipping))
        have hmW : Measurable (fun p : ScoreRowValues d × (ScoreSamplerSeed d K × Euc d) =>
            ((((p.1.1,p.1.2.1),p.1.2.2.1),
              (p.2.1.2 i.step i.attempt).2.2.1 i.row.val),p.2.2)) := by fun_prop
        have hW := (measurable_rowWeight (d := d) (S.params i.step)).comp hmW
        have hF : Measurable F := by
          exact measurable_fst.snd.snd.snd.mul ((measurable_const.add hW).div_const _)
        have hx : Measurable (fun p : ScoreRowValues d × (ScoreSamplerSeed d K × Euc d) =>
            p.1.2.2.1) := by fun_prop
        have hmB : Measurable (fun p : ScoreRowValues d × (ScoreSamplerSeed d K × Euc d) =>
            (p.2.1,(p.1.1,p.1.2.1))) := by fun_prop
        have hB := (measurable_scoreMachineBegin (d := d) S i.step (i.attempt+1)).comp hmB
        have hfinish := (measurable_scoreMachineFinish (d := d) S i.step).comp hx
        dsimp only [scoreMachineConsume]
        by_cases hi : i.row.val+1 < i.count
        · simp only [dite_eq_left hi]
          exact measurable_inr.comp (measurable_inr.comp
            (measurable_const.prodMk (measurable_fst.fst.prodMk
              (measurable_fst.snd.fst.prodMk (hx.prodMk hF)))))
        · simp only [dite_eq_right hi]
          have hcoin : Measurable (fun p : ScoreRowValues d × (ScoreSamplerSeed d K × Euc d) =>
              clampCoin (p.2.1.2 i.step i.attempt).2.2.2) := by fun_prop
          exact Measurable.ite (measurableSet_le hcoin hF) hfinish hB
      have hm : Measurable (fun p : (ScoreRowIndex K × ScoreRowValues d) ×
          (ScoreSamplerSeed d K × Euc d) => (p.1.1,(p.1.2,p.2))) := by fun_prop
      exact h.comp hm

theorem measurable_scoreMachineState (S : ScoreMachineProgram K) (n : ℕ) :
    Measurable (fun p : ScoreSamplerSeed d K × (Fin n → Euc d) =>
      scoreMachineState (d := d) S p.1 n p.2) := by
  induction n with
  | zero => exact (measurable_scoreMachineInitial (d := d) S).comp measurable_fst
  | succ n ih =>
    have hprev : Measurable (fun p : ScoreSamplerSeed d K × (Fin (n+1) → Euc d) =>
        scoreMachineState (d := d) S p.1 n (Fin.init p.2)) :=
      ih.comp (measurable_fst.prodMk (by fun_prop))
    have hm : Measurable (fun p : ScoreSamplerSeed d K × (Fin (n+1) → Euc d) =>
        (scoreMachineState (d := d) S p.1 n (Fin.init p.2), (p.1,p.2 (Fin.last n)))) :=
      hprev.prodMk (measurable_fst.prodMk ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
    exact (measurable_scoreMachineConsume (d := d) S).comp hm

/-- This is an actual oracle algorithm: its maps inspect only seeds and preceding replies. -/
def scoreSamplerAlgorithm (S : ScoreMachineProgram K) :
    Algorithm (ScoreSamplerSeed d K) (Query d) (Euc d) (Euc d) where
  query n seed r := scoreMachineQuery (d := d) S seed (scoreMachineState (d := d) S seed n r)
  stop n seed r := scoreMachineStopped (scoreMachineState (d := d) S seed n r)
  out n seed r := scoreMachineOutput (scoreMachineState (d := d) S seed n r)
  measurable_query n := by
    have hm : Measurable (fun p : ScoreSamplerSeed d K × (Fin n → Euc d) =>
        (scoreMachineState (d := d) S p.1 n p.2,p.1)) :=
      (measurable_scoreMachineState (d := d) S n).prodMk measurable_fst
    exact (measurable_scoreMachineQuery (d := d) S).comp hm
  measurable_stop n := measurable_scoreMachineStopped.comp (measurable_scoreMachineState (d := d) S n)
  measurable_out n := measurable_scoreMachineOutput.comp (measurable_scoreMachineState (d := d) S n)

/-- Analysis of the actual oracle transcript, rather than a second execution model. -/
def scoreMachineRun (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (n : ℕ) : ScoreMachineControl d K :=
  scoreMachineState (d := d) S seed n ((scoreSamplerAlgorithm S).transcript f seed n)

@[simp] theorem scoreMachineRun_zero (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) :
    scoreMachineRun S f seed 0 = scoreMachineInitial (d := d) S seed := rfl

theorem scoreMachineRun_succ (S : ScoreMachineProgram K) (f : Query d → Euc d)
    (seed : ScoreSamplerSeed d K) (n : ℕ) :
    scoreMachineRun S f seed (n+1) = scoreMachineConsume (d := d) S seed
      (scoreMachineRun S f seed n) (f (scoreMachineQuery (d := d) S seed (scoreMachineRun S f seed n))) := by
  simp only [scoreMachineRun, Algorithm.transcript_succ, scoreMachineState,
    Fin.init_snoc, Fin.snoc_last]
  rfl

theorem scoreSamplerAlgorithm_query_variance_ge (S : ScoreMachineProgram K)
    (seed : ScoreSamplerSeed d K) (f : Query d → Euc d) (n : ℕ) (delta : ℝ)
    (hcurrent : ∀ k, delta ≤ (S.params k).physicalTime)
    (hnext : ∀ k, delta ≤ (S.params k).physicalTimePlus)
    (hactive : (scoreSamplerAlgorithm S).Active f seed n) :
    delta ≤ ((scoreSamplerAlgorithm S).nthQuery f seed n).1 :=
  scoreMachineQuery_variance_ge S seed delta hcurrent hnext
    (scoreMachineRun S f seed n) (hactive n le_rfl)

end DiffusionLower.Backup
