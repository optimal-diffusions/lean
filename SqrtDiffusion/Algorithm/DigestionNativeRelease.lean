import SqrtDiffusion.Algorithm.DigestionTerminalScalar
import SqrtDiffusion.Algorithm.DigestionCutoffCalibration

/-! End-to-end source-ledger closeout on the same revised right-cell program
used for the accuracy, deterministic query bound, and cutoff-safe trace. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Digestion
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d N : ℕ}

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2000000 in
theorem ProgramConfig.right_counted_sampler_hellinger_sq_of_native_ledgers (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (pad : Draw J (RetainedVisitData d))
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]

    {D δ ε εsc localNum scoreCoeff badMass capMass numerical exceptional scoreGain capScore : ℝ}
    (hD : 0 ≤ D) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hEnd : c.b = -Real.log δ/2)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hScore : HeatScoreRisk prior δ score εsc)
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
      ∀ M : ℝ, 0 ≤ M → rowScore (panelTrAll prior hD hMom hη.le c.b)
        (posteriorScoreError prior (Oracle.normalizedField score)) s (s+h) l.1 ≤ ENNReal.ofReal M →
      squaredHellinger (reverseTransitionKernel (a := s) (b := s+h)
        prior hD hMom hη.le (le_add_of_nonneg_right hhp) l.1) (R l) ≤ localNum+scoreCoeff*M)
    (hBadBudget : badMass ≤ numerical+scoreGain*εsc^2)
    (hCapBudget : capMass ≤ ε^4/16+exceptional+capScore*εsc^2)
    (hNumeric : 8*(c.cap N J:ℝ)*localNum+16*numerical+4*exceptional ≤ ε^2/4)
    (hDrift : 8*scoreCoeff*(c.b-c.a)+16*scoreGain+4*capScore ≤ c.ell^6/c.eta)
    (hJp : 0 < c.Jp) (hCa : 0 ≤ c.Ca) (hCaMargin : c.eta*(c.m:ℝ) ≤ c.Ca)
    (hprec : Real.log (Real.sqrt (1+c.precision)) ≤ c.hf N)
    (hCount : (c.cap N J*(1+q+c.Jp*c.m+c.order):ℕ) ≤
      ((Real.sqrt c.ds+c.eta*c.ds)*c.ell^6:ℝ)) :
    let B := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B (c.nativeSelector_measurable hab hN score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let m := c.cap N J
    let base := analyticPanelGridLaw prior hD hMom hη.le hab.le N
    let exactRows := pairRows (J := J) (analyticPanelGridKernel prior (a := c.a) (b := c.b) hD hMom hη.le N)
    let exactHistory := exactLaw S P pad exactRows (initialMarginal base) m
    let native := c.nativeCountedSamplerRight d N J q hab hN hm hr
    let : IsProbabilityMeasure (native.outputLaw score) := native.outputProbability score hs
    4*squaredHellinger (initialMarginal base) (stdGaussian V[d]) ≤ ε^2/4 →
    (∫⁻ w, ∑ i : Fin m,badVisitFlag i (rowGood good i) (recordedAugmentation i m i.isLt w)
        ∂exactHistory) ≤ ENNReal.ofReal badMass →
    exactHistory.real {w | (stateAt m w).1 ≠ terminal N} ≤ capMass →
    (∀ w y trace, Replies (native.program w) y trace →
      ((trace.length:ℝ) ≤ (Real.sqrt c.ds+c.eta*c.ds)*c.ell^6 ∧
        ∀ e ∈ trace, δ ≤ e.1.variance)) ∧
    squaredHellinger (gaussianVarianceTarget prior δ) (native.outputLaw score) ≤
      ε^2+(εsc/Real.sqrt c.eta*c.ell^3)^2 := by
  intro B R S P m base exactRows exactHistory native hNative hInit hBad hCap
  have hRisk (t : ℝ) (ht : t ∈ Ioc c.a c.b) :
      (∫⁻ z,posteriorScoreError prior (Oracle.normalizedField score) (t,z)
        ∂Channel.outputLaw prior t) ≤ ENNReal.ofReal (εsc^2) :=
    posteriorScoreError_le_of_heatScoreRisk hδ (ht.2.trans_eq hEnd) hScore
  have hRef := c.nativeHellinger_of_source_ledgers hab hN hm hr score hs J q pad prior
    hD hη.le hδ hEnd hMom hRisk good hg hLocal hCoeff hBadMass hReady hInit hBad hCap
  have hNum := terminal_ledger_numeric hε hε1 hη hBadBudget hCapBudget hNumeric hDrift
  have hRates := c.right_counted_sampler_terminal_hellinger_sq d N J q hab hN hm hr
    hη1 prior δ score hs hCount (hRef.trans hNum)
  refine ⟨?_,hRates.2⟩
  intro w y trace hT
  exact ⟨hRates.1 w y trace hT,c.nativeSamplerRight_replies_variance_ge d N J q hab hN hm hr hJp
    hη.le hCa hCaMargin hprec hδ hEnd w hT⟩

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2000000 in
theorem ProgramConfig.right_counted_sampler_of_native_ledgers (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score))
    (J q : ℕ) (pad : Draw J (RetainedVisitData d))
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]

    {D δ ε εsc localNum scoreCoeff badMass capMass numerical exceptional scoreGain capScore : ℝ}
    (hD : 0 ≤ D) (hη : 0 < c.eta) (hη1 : c.eta ≤ 1) (hℓ : 0 ≤ c.ell)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hsc : 0 ≤ εsc)
    (hδ : 0 < δ) (hEnd : c.b = -Real.log δ/2)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hScore : HeatScoreRisk prior δ score εsc)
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
      ∀ M : ℝ, 0 ≤ M → rowScore (panelTrAll prior hD hMom hη.le c.b)
        (posteriorScoreError prior (Oracle.normalizedField score)) s (s+h) l.1 ≤ ENNReal.ofReal M →
      squaredHellinger (reverseTransitionKernel (a := s) (b := s+h)
        prior hD hMom hη.le (le_add_of_nonneg_right hhp) l.1) (R l) ≤ localNum+scoreCoeff*M)
    (hBadBudget : badMass ≤ numerical+scoreGain*εsc^2)
    (hCapBudget : capMass ≤ ε^4/16+exceptional+capScore*εsc^2)
    (hNumeric : 8*(c.cap N J:ℝ)*localNum+16*numerical+4*exceptional ≤ ε^2/4)
    (hDrift : 8*scoreCoeff*(c.b-c.a)+16*scoreGain+4*capScore ≤ c.ell^6/c.eta)
    (hJp : 0 < c.Jp) (hCa : 0 ≤ c.Ca) (hCaMargin : c.eta*(c.m:ℝ) ≤ c.Ca)
    (hprec : Real.log (Real.sqrt (1+c.precision)) ≤ c.hf N)
    (hCount : (c.cap N J*(1+q+c.Jp*c.m+c.order):ℕ) ≤
      ((Real.sqrt c.ds+c.eta*c.ds)*c.ell^6:ℝ)) :
    let B := c.nativeSelector (N := N) (J := J) (q := q) score
    let R := c.nativeRecorder (N := N) (J := J) score
    let S := seededReadout (probeLaw (ι := Fin d) q) B (c.nativeSelector_measurable hab hN score hs)
    let P := seededReadout (nativeNodalLaw d) R (c.nativeRecorder_measurable score hs)
    let m := c.cap N J
    let base := analyticPanelGridLaw prior hD hMom hη.le hab.le N
    let exactRows := pairRows (J := J) (analyticPanelGridKernel prior (a := c.a) (b := c.b) hD hMom hη.le N)
    let exactHistory := exactLaw S P pad exactRows (initialMarginal base) m
    let native := c.nativeCountedSamplerRight d N J q hab hN hm hr
    let : IsProbabilityMeasure (native.outputLaw score) := native.outputProbability score hs
    4*squaredHellinger (initialMarginal base) (stdGaussian V[d]) ≤ ε^2/4 →
    (∫⁻ w, ∑ i : Fin m,badVisitFlag i (rowGood good i) (recordedAugmentation i m i.isLt w)
        ∂exactHistory) ≤ ENNReal.ofReal badMass →
    exactHistory.real {w | (stateAt m w).1 ≠ terminal N} ≤ capMass →
    (∀ w y trace, Replies (native.program w) y trace →
      ((trace.length:ℝ) ≤ (Real.sqrt c.ds+c.eta*c.ds)*c.ell^6 ∧
        ∀ e ∈ trace, δ ≤ e.1.variance)) ∧
    totalVariationDistance (native.outputLaw score) (gaussianVarianceTarget prior δ) ≤
      ε+εsc/Real.sqrt c.eta*c.ell^3 := by
  intro B R S P m base exactRows exactHistory native hNative hInit hBad hCap
  have H := c.right_counted_sampler_hellinger_sq_of_native_ledgers hab hN hm hr score hs J q pad prior
    hD hη hη1 hε hε1 hδ hEnd hMom hScore good hg hLocal hCoeff hBadMass hReady
    hBadBudget hCapBudget hNumeric hDrift hJp hCa hCaMargin hprec hCount hInit hBad hCap
  exact ⟨H.1,tv_le_of_square_budget _ _ hε (by positivity) H.2⟩

end SqrtDiffusion.Algorithm.Digestion
