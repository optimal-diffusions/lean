import SqrtDiffusion.Algorithm.DigestionRightCounted
import SqrtDiffusion.Algorithm.NovemberGridPaidClockArithmetic

/-! Deterministic cutoff safety of the raw, unfiltered revised program.
Every branch, including arbitrary replies, uses only legal physical scores. -/

noncomputable section
open Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Corrector.November SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector

namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N J q r : ℕ}
attribute [local instance] Classical.propDecidable

private def ClockBound {X : Type*} (b : ℝ) (P : ScoreProgram (Fin d) X) : Prop :=
  ∀ ⦃x tr⦄, Replies P x tr → ∀ e ∈ tr, e.1.time ≤ b

private theorem clock_bound_done {X : Type*} {b : ℝ} (x : X) :
    ClockBound (d := d) b (.done x) := by
  intro _ _ hp
  cases hp
  simp

private theorem clock_bound_bind {X Y : Type*} {b : ℝ}
    {P : ScoreProgram (Fin d) X} {f : X → ScoreProgram (Fin d) Y}
    (hP : ClockBound b P) (hf : ∀ x, ClockBound b (f x)) :
    ClockBound b (P.bind f) := by
  intro x tr h e he
  obtain ⟨y,t₀,t₁,h₀,h₁,rfl⟩ := (replies_bind_iff _ _ _ _).mp h
  rcases List.mem_append.mp he with ht|ht
  · exact hP h₀ e ht
  · exact hf y h₁ e ht

private theorem clock_bound_map {X Y : Type*} {b : ℝ}
    {P : ScoreProgram (Fin d) X} (f : X → Y) (hP : ClockBound b P) :
    ClockBound b (P.map f) := clock_bound_bind hP (fun _ => clock_bound_done _)

private theorem clock_bound_ask {b : ℝ} (ev : Oracle.ScoreEvaluation (ι := Fin d))
    (h : ev.time ≤ b) : ClockBound b (normalizedAsk ev) := by
  apply clock_bound_map
  intro x tr htr e he
  cases htr with
  | call _ _ raw hr =>
    cases hr
    have heq := List.mem_singleton.mp he
    subst e
    exact h

private theorem clock_bound_probe_sum {s a b : ℝ} (z cache : V[d]) (g : List V[d])
    (hs : s+Real.log (Real.sqrt (1+a)) ≤ b) :
    ClockBound b (paidProbeSum s a z cache g) := by
  induction g with
  | nil => exact clock_bound_done _
  | cons z' gs ih =>
    rw [paidProbeSum]
    apply clock_bound_bind (clock_bound_map _ (clock_bound_ask _ hs))
    intro v
    exact clock_bound_map _ ih

private theorem clock_bound_fixed {s a b hf σ : ℝ} {i : ℕ} (hi : i < N)
    (z : V[d]) (g : Fin q → V[d]) (hs : s ≤ b)
    (ha : s+Real.log (Real.sqrt (1+a)) ≤ b) :
    ClockBound b (fixedPaidSelectorAt (J := J) hi hf a σ s z g) := by
  unfold fixedPaidSelectorAt
  apply clock_bound_bind (clock_bound_ask _ hs)
  intro cache
  split
  · exact clock_bound_done _
  · exact clock_bound_map _ (clock_bound_probe_sum _ _ _ ha)

private theorem fixed_replies_admissible {hf a σ s : ℝ} {i : Site N} (hi : i.val < N)
    (z : V[d]) (g : Fin q → V[d]) {out : Level J × V[d]} {tr}
    (h : Replies (fixedPaidSelectorAt (J := J) hi hf a σ s z g) out tr) :
    admissible i out.1 := by
  unfold fixedPaidSelectorAt at h
  obtain ⟨cache,t₀,t₁,_,hT,_⟩ := (replies_bind_iff _ _ _ _).mp h
  split at hT
  · cases hT
    exact ⟨one_dvd _, Nat.succ_le_of_lt hi⟩
  · obtain ⟨F,_,rfl⟩ := (replies_map_iff _ _ _ _).mp hT
    exact (chooseLevel_valid (J := J) hi hf σ (Real.sqrt (F / ((q:ℝ)*a)))).1.2

-- This is definitionally the same execution instance that paidPredictorTree
-- uses; no extra effect and no new query semantics are installed.
local instance : Monad (ScoreProgram (Fin d)) where
  pure := ScoreProgram.done
  bind := ScoreProgram.bind
  map := ScoreProgram.map

private theorem clock_bound_paidRun {b : ℝ} (m : NodalMesh r) (z cache : V[d])
    (O : ℕ → V[d] → ScoreProgram (Fin d) V[d]) (n : ℕ)
    (hO : ∀ i < n, ∀ x, ClockBound b (O i x)) :
    ClockBound b (paidRun (M := ScoreProgram (Fin d)) m z cache O n) := by
  induction n with
  | zero => exact clock_bound_done _
  | succ i ih =>
    rw [paidRun]
    apply clock_bound_bind (ih (fun j hj => hO j (by omega)))
    intro y
    rcases y with ⟨u,v⟩
    apply clock_bound_bind
    · unfold paidDatum
      split
      · exact clock_bound_done _
      · exact clock_bound_map _ (hO i (Nat.lt_succ_self _) u)
    · intro a
      exact clock_bound_done _

open SqrtDiffusion.Simulation.PhysicalTime

private theorem clock_bound_skeleton {b H : ℝ}
    (drift : ℝ → V[d] → ScoreProgram (Fin d) V[d])
    (hd : ∀ u ∈ Icc 0 H, ∀ v, ClockBound b (drift u v))
    (eta alpha : ℝ) (gamma : ℝ → V[d]) (leaf : V[d])
    (t : ℝ) (ht : t ≤ H) (qs : List (Simulation.OneCoin.StepSeed d))
    (hv : Simulation.OneCoin.valid d t qs) :
    ClockBound b (skeletonOracle d drift eta alpha gamma leaf t qs) := by
  induction qs generalizing t with
  | nil => exact clock_bound_done _
  | cons z zs ih =>
    rw [skeletonOracle]
    apply clock_bound_bind (ih _ (hv.2.2.1.le.trans ht) hv.2.2.2)
    intro inner
    exact clock_bound_map _ (hd _ ⟨hv.2.1.le,hv.2.2.1.le.trans ht⟩ inner.1)

private theorem clock_bound_execute {b h eta alpha : ℝ} {n : ℕ}
    (drift : ℝ → V[d] → ScoreProgram (Fin d) V[d])
    (gamma : ℝ → V[d]) (w : Simulation.OneCoin.Seed d n)
    (hd : ∀ u ∈ Icc 0 h, ∀ v, ClockBound b (drift u v)) :
    ClockBound b (executeOracle d n drift eta alpha h gamma w) := by
  unfold executeOracle
  split
  · rename_i hw
    exact clock_bound_map _ (clock_bound_skeleton drift hd eta alpha gamma _ _ le_rfl _ hw.1)
  · exact clock_bound_done _

private theorem visitRight_clock {s b h eta a R : ℝ} {n : ℕ}
    (m : NodalMesh r) (w : CellWeights m) (cells : ℕ) (z cache : V[d]) (noise : ℕ → V[d])
    (hh : 0 ≤ h) (coin : Simulation.OneCoin.Seed d n)
    (hNode : ∀ i < cells, nodeQueryTime s (m.time i) a ≤ b) (hEnd : s+h ≤ b) :
    ClockBound b (visitAfterCacheRight m w cells s a z cache noise eta R h hh coin) := by
  unfold visitAfterCacheRight
  apply clock_bound_bind
  · unfold digestionPredictorTree paidPredictorTree
    apply clock_bound_paidRun
    intro i hi x
    unfold zeroStartupOracle
    split
    · exact clock_bound_done _
    · exact clock_bound_map _ (clock_bound_ask _ (hNode i hi))
  · intro out
    apply clock_bound_map
    apply clock_bound_execute
    intro u hu y
    exact clock_bound_map _ (clock_bound_ask _ (show s+u ≤ b by linarith only [hu.2,hEnd]))

private theorem liveRowRight_clock (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (hJp : 0 < c.Jp)
    (hη : 0 ≤ c.eta) (hCa : 0 ≤ c.Ca) (hCaMargin : c.eta*(c.m:ℝ) ≤ c.Ca)
    (hprec : Real.log (Real.sqrt (1+c.precision)) ≤ c.hf N)
    (x : State N V[d]) (hx : x.1.val < N) (sel : Fin q → V[d]) (noise : ℕ → V[d])
    (tape : Level J → Simulation.OneCoin.Seed d c.order) :
    ClockBound c.b (liveRowRight c hab hN hm hr x hx sel noise tape) := by
  let s := uniformClock c.a c.b x.1
  have hend (j : Level J) (h : admissible x.1 j) : s+c.stepAt N j ≤ c.b := by
    have he : uniformClock c.a c.b (nextSite x.1 j) = s+c.stepAt N j :=
      physicalTime_nextSite_of_admissible c.a ((c.b-c.a)/N) x.1 j h
    rw [← he]
    exact (uniformClock_mem hN hab.le _).2
  have hzero : admissible x.1 (0 : Level J) := ⟨one_dvd _,Nat.succ_le_of_lt hx⟩
  have hFine : s+c.hf N ≤ c.b := by
    simpa [ProgramConfig.stepAt,SqrtDiffusion.Algorithm.UniformDyadicSelector.step,
      SqrtDiffusion.Algorithm.UniformDyadicSelector.cells] using hend 0 hzero
  have hProbe : s+Real.log (Real.sqrt (1+c.precision)) ≤ c.b := by
    linarith only [hprec,hFine]
  intro y tr ht e he
  unfold liveRowRight at ht
  obtain ⟨u,t₀,t₁,h₀,h₁,rfl⟩ := (replies_bind_iff _ _ _ _).mp ht
  rcases List.mem_append.mp he with he|he
  · exact clock_bound_fixed hx x.2 sel (uniformClock_mem hN hab.le _).2 hProbe h₀ e he
  · have ha := fixed_replies_admissible hx x.2 sel h₀
    let h := c.stepAt N u.1
    have hh : 0 < h := c.stepAt_pos hab hN u.1
    have hsmall : c.Ca⁻¹*c.eta*(c.m:ℝ) ≤ 1 := by
      by_cases hc : c.Ca = 0
      · simp [hc]
      · have hp : 0 < c.Ca := lt_of_le_of_ne hCa (Ne.symm hc)
        calc
          _ = (c.eta*(c.m:ℝ))/c.Ca := by ring
          _ ≤ _ := (div_le_one hp).2 hCaMargin
    have hn (i : ℕ) (hi : i < (c.Jp+1)*c.m) :
        nodeQueryTime s (elapsedTime h c.m c.Jp i) (c.eta*h/c.Ca) ≤ c.b := by
      have hres := paidShiftClock_mem_step hh hη hm hJp (inv_nonneg.mpr hCa) hsmall hi s
      have hE : c.eta*h/c.Ca = c.Ca⁻¹*c.eta*h := by ring
      rw [hE]
      exact hres.2.trans (hend _ ha)
    exact clock_bound_map _ (visitRight_clock _ _ _ _ _ _ hh.le _ hn (hend _ ha)) h₁ e he

private theorem clock_bound_cap {b : ℝ} {X : Type} [Zero X]
    (scale : X → X) (row : ℕ → State N X → ScoreProgram (Fin d) (State N X))
    (hrow : ∀ l v, v.1 ≠ terminal N → ClockBound b (row l v)) (m : ℕ) (x : State N X) :
    ClockBound b (cappedScoreResult scale row m x) := by
  apply clock_bound_map
  suffices ∀ l (v : State N X), ClockBound b (cappedScoreState row m l v) from this _ _
  induction m with
  | zero => exact fun _ _ => clock_bound_done _
  | succ m ih =>
    intro l v
    rw [cappedScoreState]
    split
    · exact clock_bound_done _
    · rename_i hv
      exact clock_bound_bind (hrow l v hv) (ih (l+1))

set_option synthInstance.maxSize 1024 in
/-- The actual revised right-cell sampler never queries below the declared
smoothing variance. This is true for every reply transcript, not an
almost-sure property or a zero-oracle modification of the sampler. -/
theorem ProgramConfig.nativeSamplerRight_replies_variance_ge (c : ProgramConfig)
    (d N J q : ℕ) (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m)
    (hr : 2*c.r^2 ≤ c.m) (hJp : 0 < c.Jp)
    (hη : 0 ≤ c.eta) (hCa : 0 ≤ c.Ca) (hCaMargin : c.eta*(c.m:ℝ) ≤ c.Ca)
    (hprec : Real.log (Real.sqrt (1+c.precision)) ≤ c.hf N)
    {δ : ℝ} (hδ : 0 < δ) (hb : c.b = -Real.log δ/2)
    (w : c.NativeTape d N J q) {y : V[d]} {tr : List (ScoreEvent (Fin d))}
    (ht : Replies ((c.nativeCountedSamplerRight d N J q hab hN hm hr).program w) y tr) :
    ∀ e ∈ tr, δ ≤ e.1.variance := by
  have hB : ClockBound c.b (c.nativeProgramRight hab hN hm hr w) := by
    unfold ProgramConfig.nativeProgramRight cappedProgramRight
    apply clock_bound_cap
    intro l v hv
    have hl : v.1.val < N := lt_of_le_of_ne (Nat.le_of_lt_succ v.1.isLt)
      (fun he => hv (Fin.ext he))
    rw [dite_eq_left hl]
    exact liveRowRight_clock c hab hN hm hr hJp hη hCa hCaMargin hprec v hl _ _ _
  intro e he
  have ht' := hB ht e he
  unfold Oracle.ScoreEvaluation.variance Oracle.noiseVariance
  have hExp : Real.exp (-2*c.b) = δ := by
    rw [hb,show -2*(-Real.log δ/2) = Real.log δ by ring,Real.exp_log hδ]
  rw [← hExp]
  exact Real.exp_le_exp.mpr (by linarith only [ht'])

end SqrtDiffusion.Algorithm.Digestion
