import SqrtDiffusion.Algorithm.DigestionNativeHistoryLaw
import SqrtDiffusion.Algorithm.NovemberGridExecutedTarget

/-! Transfer both ledger charges from the revised exact common tape to its
actual recorded history. No replacement by a legacy selector event. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N : ℕ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem ProgramConfig.nativeHistoryCharges_eq_sharedTape (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (pad : Draw J (RetainedVisitData d))
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hη : 0 ≤ c.eta)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (good : Site N → Level J → Set (VisitLabels d)) (hg : ∀ s j,MeasurableSet (good s j)) :
    let B := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B (c.nativeSelector_measurable hab hN score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let τ := (probeLaw (ι := Fin d) q).prod (nativeNodalLaw d)
    let T := Measure.infinitePi (fun _ : ℕ => τ)
    let dr := c.draw (N := N) (J := J) (q := q) score
    let m := c.cap N J
    let base := analyticPanelGridLaw prior hD hMom hη hab.le N
    let exactRows := pairRows (J := J) (analyticPanelGridKernel prior (a := c.a) (b := c.b) hD hMom hη N)
    let exactHistory := exactLaw S P pad exactRows (initialMarginal base) m
    ((∫⁻ w, ∑ i : Fin m,badVisitFlag i (rowGood good i) (recordedAugmentation i m i.isLt w)
        ∂exactHistory) =
      ∑ s : Site N,if s.val < N then rawVisitLaw dr pad base T m s (rawBadRow dr good s) else 0) ∧
    (exactHistory.real {w | (stateAt m w).1 ≠ terminal N} =
      (base.prod T).real {v | siteRun dr pad v m ≠ terminal N}) := by
  intro B R S P τ T dr m base exactRows exactHistory
  have hDr := c.draw_measurable (J := J) (q := q) hab hN score hs
  have hT : FreshCuts T τ := freshCuts_infinitePi τ
  have hRow (x : State N V[d]) (_ : x.1.val < N) :
      τ.map (fun w => dr (x,w)) = (S ⊗ₖ P) x := by
    change τ.map (fun w => c.draw (J := J) score (x,w)) = (S ⊗ₖ P) x
    rw [c.draw_eq_seededRound]
    exact seededRound_joint_row _ _ B R (c.nativeSelector_measurable hab hN score hs)
      (c.nativeRecorder_measurable score hs) x
  constructor
  · exact analyticPanel_exactLaw_badCount_eq_sum_raw_bad dr pad hDr T τ hT S P hRow
      prior hD hMom hη hab.le hN m good hg
  · let K := analyticPanelGridKernel prior (a := c.a) (b := c.b) hD hMom hη N
    have hExec : (base.prod T).map (recorded dr pad · m) = exactHistory :=
      recorded_law_eq_exactLaw dr pad hDr base T τ hT K
        (analyticPanelGrid_markov prior hD hMom hη hab.le hN)
        (analyticPanelGrid_diagonal prior hD hMom hη hab.le hN) S P hRow m
    have hset : MeasurableSet {h : History N J V[d] (RetainedVisitData d) m |
        (stateAt m h).1 ≠ terminal N} :=
      ((measurableSet_singleton (terminal N)).preimage (measurable_fst.comp (measurable_stateAt m))).compl
    rw [← hExec,measureReal_def,Measure.map_apply (measurable_recorded dr pad hDr m) hset]
    congr 2
    ext v
    simp [stateAt_recorded,current,readState]

end SqrtDiffusion.Algorithm.Digestion
