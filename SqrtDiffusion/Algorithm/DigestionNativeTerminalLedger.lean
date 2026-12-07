import SqrtDiffusion.Algorithm.DigestionNativeHistoryLaw
import SqrtDiffusion.Algorithm.NovemberGridAdmissibleScoreRow
import SqrtDiffusion.Algorithm.NovemberGridScoreHistory
import SqrtDiffusion.Algorithm.DigestionCapAtClock

/-! Global ledger on the actual revised raw sampler. The expectation
charges the selected source interval once on the exact path. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => SqrtDiffusion.Simulation.OneCoin.Seed
variable {d N : ℕ}

private theorem hsq_transport {A : Type*} [MeasurableSpace A]
    {P S T : Measure A}
    [IsProbabilityMeasure P] [IsProbabilityMeasure S] [IsProbabilityMeasure T] (h : S = T) :
    squaredHellinger P S = squaredHellinger P T := by
  subst T
  rfl

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2000000 in
/-- A finite-grid Hellinger proof for the *literal* counted native program.
The pre-transition row, actual history, numerical loss, and exact-side
timeout are explicit, so there is no implicit change of sampler or time grid. -/
theorem ProgramConfig.nativeHellinger_of_source_ledgers (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (pad : Draw J (RetainedVisitData d))
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    {D δ εsc initNum localNum scoreCoeff badMass capMass : ℝ}
    (hD : 0 ≤ D) (hη : 0 ≤ c.eta)
    (hδ : 0 < δ) (hEnd : c.b = -Real.log δ/2)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hScore : ∀ t ∈ Ioc c.a c.b,
      (∫⁻ z,posteriorScoreError prior (Oracle.normalizedField score) (t,z)
        ∂Channel.outputLaw prior t) ≤ ENNReal.ofReal (εsc^2))
    (good : Site N → Level J → Set (VisitLabels d))
    (hg : ∀ i j,MeasurableSet (good i j))
    (hLocal : 0 ≤ localNum) (hCoeff : 0 < scoreCoeff) (hBadMass : 0 ≤ badMass)
    (hReady : ∀ (k : Addr N J) (l : VisitLabels d), k.1.val < N → l ∈ good k.1 k.2 →
      admissible k.1 k.2 ∧
      let s := uniformClock c.a c.b k.1
      let h := c.stepAt N k.2
      let hhp := (c.stepAt_pos hab hN k.2).le
      let R := (c.readyAt (d := d) hm hr k).paidKernel c.order score c.eta (c.localRadius h) h hhp
      let : IsMarkovKernel R :=
        (c.readyAt hm hr k).paidKernel_isMarkov c.order score hs c.eta (c.localRadius h) h hhp
      ∀ M : ℝ, 0 ≤ M → rowScore (panelTrAll prior hD hMom hη c.b)
        (posteriorScoreError prior (Oracle.normalizedField score)) s (s+h) l.1 ≤ ENNReal.ofReal M →
      squaredHellinger (reverseTransitionKernel (a := s) (b := s+h)
        prior hD hMom hη (le_add_of_nonneg_right hhp) l.1) (R l) ≤ localNum+scoreCoeff*M) :
    let B := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B (c.nativeSelector_measurable hab hN score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let Q := fun k : Addr N J =>
      (c.readyAt (d := d) hm hr k).paidKernel c.order score c.eta (c.localRadius (c.stepAt N k.2))
        (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le
    let : ∀ k, IsMarkovKernel (Q k) := fun k =>
      (c.readyAt hm hr k).paidKernel_isMarkov c.order score hs c.eta
        (c.localRadius (c.stepAt N k.2)) (c.stepAt N k.2) (c.stepAt_pos hab hN k.2).le
    let m := c.cap N J
    let base := analyticPanelGridLaw prior hD hMom hη hab.le N
    let exactRows := pairRows (J := J) (analyticPanelGridKernel prior (a := c.a) (b := c.b) hD hMom hη N)
    let exactHistory := exactLaw S P pad exactRows (initialMarginal base) m
    let native := c.nativeCountedSampler d N J q hab hN hm hr
    let : IsProbabilityMeasure (native.outputLaw score) := native.outputProbability score hs
    4*squaredHellinger (initialMarginal base) (stdGaussian V[d]) ≤ initNum →
    (∫⁻ w, ∑ i : Fin m,badVisitFlag i (rowGood good i) (recordedAugmentation i m i.isLt w)
        ∂exactHistory) ≤ ENNReal.ofReal badMass →
    exactHistory.real {w | (stateAt m w).1 ≠ terminal N} ≤ capMass →
    squaredHellinger (gaussianVarianceTarget prior δ) (native.outputLaw score) ≤
      2*(initNum+4*((m:ℝ)*localNum+2*badMass+scoreCoeff*((c.b-c.a)*εsc^2)))+4*capMass := by
  intro B R S P Q hQ m base exactRows exactHistory native hOut hInit hBad hCap
  let τ := (probeLaw (ι := Fin d) q).prod (nativeNodalLaw d)
  let T := Measure.infinitePi (fun _ : ℕ => τ)
  let draw := c.draw (N := N) (J := J) (q := q) score
  have hDraw := c.draw_measurable (J := J) (q := q) hab hN score hs
  have hFresh : FreshCuts T τ := freshCuts_infinitePi τ
  have hrow (x : State N V[d]) (_ : x.1.val < N) :
      τ.map (fun w => draw (x,w)) = (S ⊗ₖ P) x := by
    change τ.map (fun w => c.draw (J := J) score (x,w)) = (S ⊗ₖ P) x
    rw [c.draw_eq_seededRound]
    exact seededRound_joint_row _ _ B R (c.nativeSelector_measurable hab hN score hs)
      (c.nativeRecorder_measurable score hs) x
  let H := implLaw S P pad Q (stdGaussian V[d]) m
  have hHist := analyticPanel_history_hellinger_le_score_bad_budget draw pad hDraw T τ hFresh
    S P hrow prior hD hMom hη hab.le hN m (rowGood good) (measurableSet_rowGood good hg)
    (Oracle.normalizedField score) (Oracle.measurable_normalizedField hs) hScore Q (stdGaussian V[d])
    (d := localNum) (c := scoreCoeff) (Bbad := badMass) hLocal hCoeff hBadMass
    (fun i p ha hgood => by
      obtain ⟨had,hL⟩ := hReady ((liftedInput i p).1.1,p.2.1)
        ((liftedInput i p).1.2,p.2.2) ha hgood
      exact analyticPanel_liveLoss_admissible_of_physical prior hD hMom hη hab.le hN Q i p
        ha had (posteriorScoreError prior (Oracle.normalizedField score)) hL) hBad
  have hHist' : squaredHellinger exactHistory H ≤
      initNum+4*((m:ℝ)*localNum+2*badMass+scoreCoeff*((c.b-c.a)*εsc^2)) :=
    hHist.trans (add_le_add_left hInit _)
  have hc := analyticPanel_cap_transfer_at_clock draw pad hDraw T τ hFresh S P hrow
    prior hD hMom hη hδ hab.le hEnd hN m H
  have hscale : Real.exp (-c.b) = Real.sqrt δ := by
    rw [hEnd, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hδ]
    congr 1
    ring
  have he : native.outputLaw score = H.map (capOutput m δ) := by
    calc
      _ = H.map (c.nativeReadout ∘ stateAt m) :=
        c.nativeSampler_outputLaw_eq_recordedHistory hab hN hm hr score hs J q pad
      _ = _ := by
        congr 1
        funext w
        simp only [ProgramConfig.nativeReadout,Function.comp_def,capOutput,hscale]
  let : IsProbabilityMeasure (H.map (capOutput m δ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_capOutput m δ).aemeasurable).mpr inferInstance
  rw [hsq_transport (P := gaussianVarianceTarget prior δ) he]
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hHist' (by norm_num))
    (mul_le_mul_of_nonneg_left hCap (by norm_num)))

end SqrtDiffusion.Algorithm.Digestion
