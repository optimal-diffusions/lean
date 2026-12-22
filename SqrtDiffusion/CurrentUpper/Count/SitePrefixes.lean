import SqrtDiffusion.CurrentUpper.Count.RetainedPrefix
import SqrtDiffusion.CurrentUpper.SiteIndexedHistory

/-! Restricting a deterministic-site recording and forgetting unselected data preserve the visited states. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open MeasureTheory ProbabilityTheory Set Preorder
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z A B Ξ : Type u}

theorem siteIndexedRun_level_congr (D : State N Z × Ξ → Draw J A)
    (E : State N Z × Ξ → Draw J B) (pad : Draw J A) (pad' : Draw J B)
    (hpad : pad.1=pad'.1) (hlevel : ∀x,(D x).1=(E x).1)
    (v : Sample N Z Ξ) (n : ℕ) : siteIndexedRun D pad v n=siteIndexedRun E pad' v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nextSite _ _=nextSite _ _
    rw [ih]
    congr 1
    simp only [siteIndexedDraw]
    split_ifs <;> simp only [hlevel,hpad]

variable [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

omit [MeasurableSpace Ξ] in
theorem siteIndexedRecorded_restrict (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (v : Sample N Z Ξ) {k n : ℕ} (hk : k≤n) :
    frestrictLe₂ hk (siteIndexedRecorded D pad v n)=siteIndexedRecorded D pad v k := by
  induction n with
  | zero =>
    have he : k=0:=by omega
    subst k
    rfl
  | succ n ih =>
    by_cases he : k=n+1
    · subst k; rfl
    · have hkn : k≤n:=by omega
      change frestrictLe₂ hk (recordedAppend n _)=_
      have hcomp : frestrictLe₂ hk (recordedAppend n
          (siteIndexedRecorded D pad v n,(siteIndexedDraw D pad v (siteIndexedRun D pad v n),
            siteIndexedCurrent D pad v (n+1))))=
          frestrictLe₂ hkn (frestrictLe₂ (Nat.le_succ n) (recordedAppend n
          (siteIndexedRecorded D pad v n,(siteIndexedDraw D pad v (siteIndexedRun D pad v n),
            siteIndexedCurrent D pad v (n+1))))) := rfl
      rw [hcomp,recordedAppend_restrict]
      exact ih hkn

omit [MeasurableSpace Ξ] in
theorem retainedIncoming_siteIndexedRecorded (D : State N Z × Ξ → Draw J A)
    (pad : Draw J A) (dummy : A×State N Z) (v : Sample N Z Ξ) {k n : ℕ} (hk : k≤n) :
    retainedIncoming (sourceRetainRecorded dummy n (siteIndexedRecorded D pad v n)) k=
      siteIndexedCurrent D pad v k := by
  rw [retainedIncoming_sourceRetainRecorded dummy n _ hk,siteIndexedRecorded_restrict,
    siteIndexed_stateAt]

end SqrtDiffusion.CurrentUpper.Count
