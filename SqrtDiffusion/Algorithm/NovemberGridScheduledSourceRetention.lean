import SqrtDiffusion.Algorithm.NovemberGridSourceRetention
import SqrtDiffusion.Predictor.NovemberStartingCapsGoodSet
import SqrtDiffusion.Predictor.NovemberPaperSourceRetention

/-! The finite Picard retention chain at an actual selected grid visit:
the measurable P1/Frobenius starting set provides the caps, the normalized
schedule supplies the nominal transport estimate, and the actual visit
preserves fresh predictor randomness. There is no assumed nominal bound or
abstract starting-caps witness in these selected-visit theorems. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- At the actual clock, the level's measurable P1/Frobenius starting set
provides the caps for the normalized selected-level schedule. The joint
retained law has the original fresh predictor tape, with no renormalization. -/
theorem analyticPanel_selected_picardGate_of_scheduled_source
    {N J : ℕ} {SelectorSeed PredictorSeed Out : Type}
    [MeasurableSpace SelectorSeed] [MeasurableSpace PredictorSeed] [MeasurableSpace Out]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (μ : Measure SelectorSeed) [IsProbabilityMeasure μ]
    (ν : Measure PredictorSeed) [IsProbabilityMeasure ν]
    (draw : State N E × (SelectorSeed × PredictorSeed) → Draw J Out)
    (pad : Draw J Out) (hDraw : Measurable draw)
    (S : State N E × SelectorSeed → Level J) (hS : Measurable S)
    (n : ℕ) (s : Site N) (hs : s.val < N) (j : Level J)
    (h γ τ p ℓ : ℝ) (KPic : ℕ)
    {lev D κ f amp ρ : ℝ}
    (hp : 4 ≤ p) (hh : 0 ≤ h) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16)
    (hτ : 0 < τ) (hτh : τ ≤ h) (hτp : τ ≤ 1/(p*D))
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hκ : 1 ≤ κ) (hf : 1 ≤ f) (ha : 0 ≤ amp) (haf : amp ≤ 1/360)
    (hρ : SelectedMargins.StepSmall f (160*κ) (1/32) ρ)
    (hbud : p*h*lev ≤ (4/5)*ρ) (hbudD : p*h*Real.sqrt D ≤ (4/5)*ρ)
    (hℓ : 0 ≤ ℓ) (hmoment : 6*(ℓ+1+Real.log (2+D)) ≤ p)
    (hx : ℓ/p ≤ 1/5120) (hxa : ℓ/p ≤ amp^2/(11520*f)) :
    let clock := uniformClock a b s
    let initial := picardSourceStartingSet prior clock (κ*D) (f*lev)
    let R := picardRetainedStart prior initial clock h γ τ p ℓ (KPic+1)
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let M := selectedStart (liveStart draw pad P T n s) (seededReadout μ S hS) s j
    let Lvisit := ((rawVisitLaw draw pad P T n s).restrict
      {v : E × (SelectorSeed × PredictorSeed) | S ((s,v.1),v.2.1) = j}).map
      (fun v => (v.1,v.2.2))
    Lvisit.restrict (R ×ˢ univ) = (M.restrict R).prod ν ∧
      Lvisit ((initial \ R) ×ˢ univ) ≤
        ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*
          ENNReal.ofReal (SelectedMargins.rateCoeff f (160*κ) (1/32) (32*κ) amp ρ)*
          ENNReal.ofReal (Real.exp (3-ℓ)) := by
  dsimp only
  apply analyticPanel_selected_gate_of_nominal_bound prior hC hm heta hab hN μ ν draw pad
    hDraw S hS n s hs j
  have hκD : 1 ≤ κ*D := one_le_mul_of_one_le_of_one_le hκ hD
  have haK : 2*amp^2 ≤ 32*κ := by
    have ha2 : amp^2 ≤ (1/360 : ℝ)^2 := (sq_le_sq₀ ha (by norm_num)).2 haf
    linarith only [ha2,hκ]
  apply measure_picardRetainedStart_exception_of_selected_schedule prior _
    (measurableSet_picardSourceStartingSet prior _ _ _) _ h γ τ p ℓ (KPic+1)
    (memLp_prior_of_nn_moment prior hm) hp hh hγ hγₛ hτ hτh hτp hlev hlevD hD hf
    (by positivity) (by positivity) ha haf haK (by norm_num) hρ hbud hbudD
    hℓ hmoment hx hxa
  simpa only [mul_assoc] using picardStartingCaps_on_sourceStartingSet prior
    (uniformClock a b s) (F := f*lev) hκD

/-- Actual selected tape and the closed paper-confidence loss
`(KPic+1)·D·exp(-ℓ/2)` on the concrete measurable starting set. The
normalized schedule is the same one used in the Appendix parameter choice,
including `τ=min(h,1/(pD))` and the zeroth Picard test. -/
theorem analyticPanel_selected_picardGate_of_confidence_source
    {N J : ℕ} {SelectorSeed PredictorSeed Out : Type}
    [MeasurableSpace SelectorSeed] [MeasurableSpace PredictorSeed] [MeasurableSpace Out]
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (μ : Measure SelectorSeed) [IsProbabilityMeasure μ]
    (ν : Measure PredictorSeed) [IsProbabilityMeasure ν]
    (draw : State N E × (SelectorSeed × PredictorSeed) → Draw J Out)
    (pad : Draw J Out) (hDraw : Measurable draw)
    (S : State N E × SelectorSeed → Level J) (hS : Measurable S)
    (n : ℕ) (s : Site N) (hs : s.val < N) (j : Level J)
    (h γ L₀ conf : ℝ) (KPic : ℕ)
    {lev D κ f amp bLog Csp kbar : ℝ}
    (Psch : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) amp bLog Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hκ : 1 ≤ κ) (hf : 1 ≤ f) (ha : 0 ≤ amp) (haf : amp ≤ 1/360)
    (hconf : 1 ≤ conf) (hL₀ : 1 ≤ L₀)
    (hl : (conf*L₀)*h*lev = Psch.step) (hd : (conf*L₀)*h*Real.sqrt D ≤ Psch.step)
    (hlog : Real.log (2+D) ≤ bLog*(Csp*(conf*L₀)))
    (hbar : 0 ≤ kbar) (hk : 32*κ ≤ kbar*conf)
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*kbar+22) ≤ Csp) :
    let clock := uniformClock a b s
    let initial := picardSourceStartingSet prior clock (κ*D) (f*lev)
    let ℓ := Csp*(conf*L₀)
    let p := Psch.amp*ℓ
    let τ := min h (1/(p*D))
    let R := picardRetainedStart prior initial clock h γ τ p ℓ (KPic+1)
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab N
    let M := selectedStart (liveStart draw pad P T n s) (seededReadout μ S hS) s j
    let Lvisit := ((rawVisitLaw draw pad P T n s).restrict
      {v : E × (SelectorSeed × PredictorSeed) | S ((s,v.1),v.2.1) = j}).map
      (fun v => (v.1,v.2.2))
    Lvisit.restrict (R ×ˢ univ) = (M.restrict R).prod ν ∧
      Lvisit ((initial \ R) ×ˢ univ) ≤
        ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-ℓ/2)) := by
  dsimp only
  apply analyticPanel_selected_gate_of_nominal_bound prior hC hm heta hab hN μ ν draw pad
    hDraw S hS n s hs j
  have hκD : 1 ≤ κ*D := one_le_mul_of_one_le_of_one_le hκ hD
  have haK : 2*amp^2 ≤ 32*κ := by
    have ha2 : amp^2 ≤ (1/360 : ℝ)^2 := (sq_le_sq₀ ha (by norm_num)).2 haf
    linarith only [ha2,hκ]
  apply measure_picardRetainedStart_exception_of_confidence_schedule prior _
    (measurableSet_picardSourceStartingSet prior _ _ _) _ h γ L₀ conf (KPic+1)
    (memLp_prior_of_nn_moment prior hm) Psch hh hγ hγₛ hlev hlevD hD hf
    (by positivity) (by positivity) ha haf haK (by norm_num) hconf hL₀ hl hd hlog hbar hk hsp
  simpa only [mul_assoc] using picardStartingCaps_on_sourceStartingSet prior
    (uniformClock a b s) (F := f*lev) hκD

end SqrtDiffusion.NovemberGridPadding.SinglePath
