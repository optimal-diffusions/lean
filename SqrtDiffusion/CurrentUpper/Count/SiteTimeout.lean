import SqrtDiffusion.CurrentUpper.Count.SitePartition

/-! Exact ties at the cap are terminal success; only a strictly larger first-terminal count times out. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z A Ξ : Type u}
variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A)

theorem siteVisitCount_le_iff_terminal (v : Sample N Z Ξ) (k : ℕ) :
    siteVisitCount D pad v≤k ↔ siteIndexedRun D pad v k=terminal N := by
  constructor
  · intro hk
    have hmono:=siteIndexed_mono D pad v hk
    rw [siteVisitCount_terminal] at hmono
    apply Fin.ext
    have hb:=(siteIndexedRun D pad v k).isLt
    change N≤(siteIndexedRun D pad v k).val at hmono
    change (siteIndexedRun D pad v k).val=N
    omega
  · intro hk
    exact Nat.find_min' _ hk

theorem siteVisitCount_timeout (v : Sample N Z Ξ) (cap : ℕ) :
    siteIndexedRun D pad v cap≠terminal N ↔ cap<siteVisitCount D pad v := by
  constructor
  · intro hn
    exact lt_of_not_ge (fun h => hn ((siteVisitCount_le_iff_terminal D pad v cap).1 h))
  · intro hl he
    exact not_le_of_gt hl ((siteVisitCount_le_iff_terminal D pad v cap).2 he)

theorem siteVisitCount_full_grid (v : Sample N Z Ξ) (cap : ℕ) (hc : N≤cap) :
    siteIndexedRun D pad v cap=terminal N :=
  (siteVisitCount_le_iff_terminal D pad v cap).1 ((siteVisitCount_le_grid D pad v).trans hc)

end SqrtDiffusion.CurrentUpper.Count
