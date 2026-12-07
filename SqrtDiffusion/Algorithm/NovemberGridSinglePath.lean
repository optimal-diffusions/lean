import SqrtDiffusion.Algorithm.NovemberGridRecordingHorizon

/-! Read the adapted November finite history from one grid path and one
external seed tape. Repeated terminal padding reads the same carried endpoint. -/

open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z A Ξ : Type u}
variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A)

abbrev Path (N : ℕ) (Z : Type u) := Site N → Z
abbrev Sample (N : ℕ) (Z Ξ : Type u) := Path N Z × (ℕ → Ξ)

def readState (x : Path N Z) (s : Site N) : State N Z := (s,x s)

def drawAt (v : Sample N Z Ξ) (i : ℕ) (s : Site N) : Draw J A :=
  if s.val < N then D (readState v.1 s,v.2 i) else pad

def siteRun (v : Sample N Z Ξ) : ℕ → Site N
  | 0 => ⟨0,Nat.zero_lt_succ N⟩
  | i+1 => nextSite (siteRun v i) (drawAt D pad v i (siteRun v i)).1

def current (v : Sample N Z Ξ) (i : ℕ) : State N Z :=
  readState v.1 (siteRun D pad v i)

variable [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

def recorded (v : Sample N Z Ξ) : (i : ℕ) → History N J Z A i
  | 0 => initialRecorded (current D pad v 0)
  | i+1 => recordedAppend i (recorded v i,
      (drawAt D pad v i (siteRun D pad v i),current D pad v (i+1)))

omit [MeasurableSpace Ξ] in
theorem stateAt_recorded (v : Sample N Z Ξ) (i : ℕ) :
    stateAt i (recorded D pad v i) = current D pad v i := by
  cases i with
  | zero => rfl
  | succ i => exact stateAt_append i _

theorem measurable_eval :
    Measurable (fun p : Site N × Path N Z => p.2 p.1) :=
  measurable_from_prod_countable_right fun s => measurable_pi_apply s

theorem measurable_drawAt (hD : Measurable D) (i : ℕ) :
    Measurable (fun p : Sample N Z Ξ × Site N => drawAt D pad p.1 i p.2) := by
  apply Measurable.ite
  · exact (MeasurableSet.of_discrete : MeasurableSet {s : Site N | s.val < N}).preimage measurable_snd
  · exact hD.comp ((measurable_snd.prodMk (measurable_eval.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
  · exact measurable_const

theorem measurable_siteRun (hD : Measurable D) (i : ℕ) :
    Measurable (fun v : Sample N Z Ξ => siteRun D pad v i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    exact (measurable_of_finite (fun p : Site N × Level J => nextSite p.1 p.2)).comp
      (ih.prodMk (measurable_fst.comp ((measurable_drawAt D pad hD i).comp
        (measurable_id.prodMk ih))))

theorem measurable_current (hD : Measurable D) (i : ℕ) :
    Measurable (fun v : Sample N Z Ξ => current D pad v i) :=
  (measurable_siteRun D pad hD i).prodMk (measurable_eval.comp
    ((measurable_siteRun D pad hD i).prodMk measurable_fst))

theorem measurable_recorded (hD : Measurable D) (i : ℕ) :
    Measurable (fun v : Sample N Z Ξ => recorded D pad v i) := by
  induction i with
  | zero => exact initialRecorded.measurable.comp (measurable_current D pad hD 0)
  | succ i ih =>
    exact (recordedAppend i).measurable.comp (ih.prodMk
      (((measurable_drawAt D pad hD i).comp (measurable_id.prodMk
        (measurable_siteRun D pad hD i))).prodMk (measurable_current D pad hD (i+1))))

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem siteRun_mono (v : Sample N Z Ξ) : Monotone (siteRun D pad v) := by
  apply monotone_nat_of_le_succ
  intro i
  change (siteRun D pad v i).val ≤ min N
    ((siteRun D pad v i).val + lengthSlots (drawAt D pad v i (siteRun D pad v i)).1)
  exact le_min (Nat.le_of_lt_succ (siteRun D pad v i).isLt) (Nat.le_add_right _ _)

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem siteRun_ge (v : Sample N Z Ξ) (i : ℕ) :
    min N i ≤ (siteRun D pad v i).val := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := progress_site (siteRun D pad v i) (drawAt D pad v i (siteRun D pad v i)).1
    change min N (i+1) ≤ (nextSite (siteRun D pad v i)
      (drawAt D pad v i (siteRun D pad v i)).1).val
    omega

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem siteRun_terminal (v : Sample N Z Ξ) {i : ℕ} (hi : N ≤ i) :
    siteRun D pad v i = terminal N := by
  apply Fin.ext
  have h := siteRun_ge D pad v i
  have ht := (siteRun D pad v i).isLt
  simp only [min_eq_left hi] at h
  change (siteRun D pad v i).val = N
  omega

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
/-- If the current site is at most the cut, changing later path values
does not change any selected site through this round. -/
theorem siteRun_causal (x y : Path N Z) (ξ : ℕ → Ξ) (t : Site N)
    (hxy : ∀ s ≤ t, x s = y s) (i : ℕ) (hcut : siteRun D pad (x,ξ) i ≤ t) :
    siteRun D pad (x,ξ) i = siteRun D pad (y,ξ) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hs : siteRun D pad (x,ξ) i ≤ t :=
      (siteRun_mono D pad (x,ξ) (Nat.le_succ _)).trans hcut
    have ht := ih hs
    have hv := hxy _ hs
    change nextSite (siteRun D pad (x,ξ) i) (drawAt D pad (x,ξ) i (siteRun D pad (x,ξ) i)).1 =
      nextSite (siteRun D pad (y,ξ) i) (drawAt D pad (y,ξ) i (siteRun D pad (y,ξ) i)).1
    rw [← ht]
    simp [drawAt, readState, hv]

omit [MeasurableSpace Ξ] in
theorem recorded_causal (x y : Path N Z) (ξ : ℕ → Ξ) (t : Site N)
    (hxy : ∀ s ≤ t, x s = y s) (i : ℕ) (hcut : siteRun D pad (x,ξ) i ≤ t) :
    recorded D pad (x,ξ) i = recorded D pad (y,ξ) i := by
  induction i with
  | zero =>
    change initialRecorded ((0 : Site N),x 0) = initialRecorded ((0 : Site N),y 0)
    exact congrArg initialRecorded (Prod.ext rfl (hxy _ hcut))
  | succ i ih =>
    have hp := (siteRun_mono D pad (x,ξ) (Nat.le_succ i)).trans hcut
    have hprev := siteRun_causal D pad x y ξ t hxy i hp
    have hnow := siteRun_causal D pad x y ξ t hxy (i+1) hcut
    have hval := hxy _ hp
    have hz := hxy _ hcut
    have hd : drawAt D pad (x,ξ) i (siteRun D pad (x,ξ) i) =
        drawAt D pad (y,ξ) i (siteRun D pad (y,ξ) i) := by
      rw [← hprev]
      simp [drawAt, readState, hval]
    have hc : current D pad (x,ξ) (i+1) = current D pad (y,ξ) (i+1) := by
      apply Prod.ext hnow
      change x (siteRun D pad (x,ξ) (i+1)) = y (siteRun D pad (y,ξ) (i+1))
      rw [← hnow]
      exact hz
    rw [recorded, recorded, ih hp, hd, hc]

variable (P : Measure (Path N Z)) (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T]

/-- A site-restricted visit is dominated by its deterministic-time marginal.
No conditioning on the event of reaching the site is used. -/
theorem restricted_visits_le (n : ℕ) (s : Site N) (B : Set Z) (hB : MeasurableSet B) :
    (P.prod T) {v | ∃ i < n, siteRun D pad v i = s ∧ s.val < N ∧
        (stateAt i (recorded D pad v i)).2 ∈ B} ≤ P.map (fun x => x s) B := by
  have hm : Measurable (fun v : Sample N Z Ξ => v.1 s) :=
    (measurable_pi_apply s).comp measurable_fst
  calc
    _ ≤ (P.prod T) ((fun v : Sample N Z Ξ => v.1 s) ⁻¹' B) := by
      apply measure_mono
      rintro v ⟨i,_,h,_,hz⟩
      simpa [stateAt_recorded, current, readState, h] using hz
    _ = ((P.prod T).map (fun v : Sample N Z Ξ => v.1 s)) B :=
      (Measure.map_apply hm hB).symm
    _ = _ := by
      change ((P.prod T).map ((fun x : Path N Z => x s) ∘ Prod.fst)) B = _
      rw [← Measure.map_map (measurable_pi_apply s) measurable_fst,
        (show (P.prod T).map Prod.fst = P from Measure.fst_prod)]

/-- The exact output is the terminal coordinate of the same input path,
followed by the common measurable output map. -/
theorem terminal_output_law {Y : Type*} [MeasurableSpace Y] {n : ℕ} (hn : N ≤ n)
    (scale : Z → Y) (hscale : Measurable scale) :
    (P.prod T).map (fun v => scale (stateAt n (recorded D pad v n)).2) =
      (P.map (fun x => x (terminal N))).map scale := by
  have hfun : (fun v : Sample N Z Ξ => scale (stateAt n (recorded D pad v n)).2) =
      (fun v : Sample N Z Ξ => scale (v.1 (terminal N))) := by
    funext v
    simp [stateAt_recorded, current, readState, siteRun_terminal D pad v hn]
  rw [hfun]
  change (P.prod T).map ((scale ∘ (fun x : Path N Z => x (terminal N))) ∘ Prod.fst) = _
  rw [← Measure.map_map (hscale.comp (measurable_pi_apply _)) measurable_fst,
    (show (P.prod T).map Prod.fst = P from Measure.fst_prod)]
  exact (Measure.map_map hscale
    (show Measurable (fun x : Path N Z => x (terminal N)) from measurable_pi_apply _)).symm

end SqrtDiffusion.NovemberGridPadding.SinglePath
