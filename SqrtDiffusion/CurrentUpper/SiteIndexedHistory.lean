import SqrtDiffusion.Algorithm.NovemberGridSeededRows

/-! A comparison history reads its independent tape at the deterministic
site, including sites that the run never visits. Terminal rows are pure padding. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z A Ξ : Type u}
variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A)

def siteIndexedDraw (v : Sample N Z Ξ) (s : Site N) : Draw J A :=
  if s.val<N then D (readState v.1 s,v.2 s.val) else pad

def siteIndexedRun (v : Sample N Z Ξ) : ℕ → Site N
  | 0 => 0
  | i+1 => nextSite (siteIndexedRun v i) (siteIndexedDraw D pad v (siteIndexedRun v i)).1

def siteIndexedCurrent (v : Sample N Z Ξ) (i : ℕ) : State N Z :=
  readState v.1 (siteIndexedRun D pad v i)

variable [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

def siteIndexedRecorded (v : Sample N Z Ξ) : (i : ℕ) → History N J Z A i
  | 0 => initialRecorded (siteIndexedCurrent D pad v 0)
  | i+1 => recordedAppend i (siteIndexedRecorded v i,
      (siteIndexedDraw D pad v (siteIndexedRun D pad v i),siteIndexedCurrent D pad v (i+1)))

omit [MeasurableSpace Ξ] in
theorem siteIndexed_stateAt (v : Sample N Z Ξ) (i : ℕ) :
    stateAt i (siteIndexedRecorded D pad v i)=siteIndexedCurrent D pad v i := by
  cases i with
  | zero => rfl
  | succ i => exact stateAt_append i _

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem siteIndexed_progress (v : Sample N Z Ξ) (i : ℕ) :
    min N ((siteIndexedRun D pad v i).val+1)≤(siteIndexedRun D pad v (i+1)).val :=
  progress_site _ _

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem siteIndexed_mono (v : Sample N Z Ξ) : Monotone (siteIndexedRun D pad v) := by
  apply monotone_nat_of_le_succ
  intro i
  have hp:=(siteIndexedRun D pad v i).isLt
  have h:=siteIndexed_progress D pad v i
  change (siteIndexedRun D pad v i).val≤(siteIndexedRun D pad v (i+1)).val
  omega

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem siteIndexed_terminal (v : Sample N Z Ξ) {i : ℕ} (hi : N ≤ i) :
    siteIndexedRun D pad v i=terminal N := by
  have h : ∀ k,min N k≤(siteIndexedRun D pad v k).val := by
    intro k
    induction k with
    | zero => simp [siteIndexedRun]
    | succ k ih => have hp:=siteIndexed_progress D pad v k; omega
  apply Fin.ext
  have hp:=(siteIndexedRun D pad v i).isLt
  have hb:=h i
  simp only [min_eq_left hi] at hb
  change (siteIndexedRun D pad v i).val=N
  omega

omit [MeasurableSpace Ξ] in
/-- The current site and complete previous history use only arrays strictly
before the current site. This includes every padded terminal history. -/
theorem siteIndexed_prefix (x : Path N Z) (ξ ξ' : ℕ → Ξ) (a i : ℕ)
    (hξ : ∀ k<a,ξ k=ξ' k) (hcut : (siteIndexedRun D pad (x,ξ) i).val≤a) :
    siteIndexedRun D pad (x,ξ) i=siteIndexedRun D pad (x,ξ') i ∧
      siteIndexedRecorded D pad (x,ξ) i=siteIndexedRecorded D pad (x,ξ') i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have hprev : (siteIndexedRun D pad (x,ξ) i).val≤(siteIndexedRun D pad (x,ξ) (i+1)).val:=
      siteIndexed_mono D pad (x,ξ) (Nat.le_succ i)
    have hm : (siteIndexedRun D pad (x,ξ) i).val≤a:=hprev.trans hcut
    obtain ⟨hr,hh⟩:=ih hm
    have hd : siteIndexedDraw D pad (x,ξ) (siteIndexedRun D pad (x,ξ) i)=
        siteIndexedDraw D pad (x,ξ') (siteIndexedRun D pad (x,ξ') i) := by
      rw [←hr]
      by_cases hl : (siteIndexedRun D pad (x,ξ) i).val<N
      · have hp:=siteIndexed_progress D pad (x,ξ) i
        have hk : (siteIndexedRun D pad (x,ξ) i).val<a:=by omega
        simp only [siteIndexedDraw,hl,ite_true]
        rw [hξ _ hk]
      · simp only [siteIndexedDraw,hl,ite_false]
    have hn : siteIndexedRun D pad (x,ξ) (i+1)=siteIndexedRun D pad (x,ξ') (i+1):=by
      change nextSite _ _=nextSite _ _
      rw [hd,hr]
    refine ⟨hn,?_⟩
    simp only [siteIndexedRecorded]
    rw [hh,hd]
    have hc : siteIndexedCurrent D pad (x,ξ) (i+1)=siteIndexedCurrent D pad (x,ξ') (i+1):=
      congrArg (readState x) hn
    rw [hc]

theorem measurable_siteIndexedDraw (hD : Measurable D) :
    Measurable (fun p : Sample N Z Ξ × Site N => siteIndexedDraw D pad p.1 p.2) := by
  have he : Measurable (fun p : Site N × (ℕ → Ξ) => p.2 p.1.val):=
    measurable_from_prod_countable_right fun s => measurable_pi_apply s.val
  refine Measurable.ite ((MeasurableSet.of_discrete : MeasurableSet {s : Site N | s.val<N}).preimage measurable_snd) ?_ measurable_const
  exact hD.comp ((measurable_snd.prodMk (measurable_eval.comp
    (measurable_snd.prodMk measurable_fst.fst))).prodMk
      (he.comp (measurable_snd.prodMk measurable_fst.snd)))

theorem measurable_siteIndexedRun (hD : Measurable D) (i : ℕ) :
    Measurable (fun v : Sample N Z Ξ => siteIndexedRun D pad v i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    exact (measurable_of_finite (fun p : Site N × Level J => nextSite p.1 p.2)).comp
      (ih.prodMk (measurable_fst.comp ((measurable_siteIndexedDraw D pad hD).comp (measurable_id.prodMk ih))))

theorem measurable_siteIndexedCurrent (hD : Measurable D) (i : ℕ) :
    Measurable (fun v : Sample N Z Ξ => siteIndexedCurrent D pad v i) :=
  (measurable_siteIndexedRun D pad hD i).prodMk (measurable_eval.comp
    ((measurable_siteIndexedRun D pad hD i).prodMk measurable_fst))

theorem measurable_siteIndexedRecorded (hD : Measurable D) (i : ℕ) :
    Measurable (fun v : Sample N Z Ξ => siteIndexedRecorded D pad v i) := by
  induction i with
  | zero => exact initialRecorded.measurable.comp (measurable_siteIndexedCurrent D pad hD 0)
  | succ i ih =>
    exact (recordedAppend i).measurable.comp (ih.prodMk
      (((measurable_siteIndexedDraw D pad hD).comp (measurable_id.prodMk
        (measurable_siteIndexedRun D pad hD i))).prodMk (measurable_siteIndexedCurrent D pad hD (i+1))))

end SqrtDiffusion.CurrentUpper
