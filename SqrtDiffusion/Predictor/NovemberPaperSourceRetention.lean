import SqrtDiffusion.Predictor.NovemberScheduledSourceRetention
import SqrtDiffusion.Predictor.NovemberSelectedConfidence

/-! Choose the numerical constants once, then use the exact Appendix
Parameters schedule for every candidate level and the nominal retained set. -/
noncomputable section
open Set MeasureTheory SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

namespace SelectedMargins

/-- Parameters chosen once from the fixed caps, before the candidate level,
dimension, step and number of rounds. `b` is the uniform log-scale coefficient. -/
structure PaperSchedule (f w c k₀ a b Csp : ℝ) where
  amp : ℝ
  step : ℝ
  margin : ℝ
  amp_pos : 0 < amp
  step_pos : 0 < step
  margin_pos : 0 < margin
  small : StepSmall f w c margin
  grid : 4*meshCoeff c*k₀*margin ≤ 1
  gauss : margin^2*gaussCoeff f w c k₀ a ≤ 2
  step_bound : amp*Csp*step ≤ (4/5)*margin
  high_moment : ∀ {ℓ D : ℝ}, 1 ≤ ℓ → Real.log (2+D) ≤ b*ℓ →
    let p := amp*ℓ
    4 ≤ p ∧ 6*(ℓ+1+Real.log (2+D)) ≤ p ∧ ℓ/p ≤ 1/5120 ∧ ℓ/p ≤ a^2/(11520*f)

/-- The numerical packet exists independently of the candidate level and
dimension. As in the paper, a choice of fixed P1 cap constants may already
depend on an earlier fixed confidence coefficient. -/
theorem nonempty_paperSchedule {f w c k₀ a b Csp : ℝ}
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hc : 0 < c) (hk₀ : 0 ≤ k₀) (ha : 0 < a)
    (hb : 0 ≤ b) (hsp : 0 < Csp) : Nonempty (PaperSchedule f w c k₀ a b Csp) := by
  have hf0 : 0 < f := by linarith only [hf]
  obtain ⟨Camp,hamp,hMoment⟩ := exists_moment_coefficient ha hf0 hb
  obtain ⟨ρ,hρ,hsmall,hGrid,hGauss⟩ := exists_confidence_step (a := a) hf hw hc hk₀
  obtain ⟨ch,hch,hstep⟩ := exists_paper_stepsize hamp hsp hρ
  exact ⟨⟨Camp,ch,ρ,hamp,hch,hρ,hsmall,hGrid,hGauss,hstep,hMoment⟩⟩

end SelectedMargins

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The literal manuscript schedule, with `p=C_amp ℓ`, `ℓ=C_sp L₁`, and
`τ=min(h,1/(pD))`. Neither all twelve scalar gates nor the four moment
margins need be passed at each visit. Starting caps remain abstract. -/
theorem measure_picardRetainedStart_exception_of_paper_schedule
    (prior : Measure E) [IsProbabilityMeasure prior]
    (initial : Set E) (hInitial : MeasurableSet initial)
    (s h γ L₁ : ℝ) (N : ℕ) (hprior : MemLp id 2 prior)
    {lev D f w k₀ a b Csp c : ℝ} (P : SelectedMargins.PaperSchedule f w c k₀ a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hk₀ : 0 < k₀) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (haK : 2*a^2 ≤ k₀) (hc : 0 < c) (hL₁ : 0 < L₁) (hsp : 0 < Csp)
    (hl : L₁*h*lev = P.step) (hd : L₁*h*Real.sqrt D ≤ P.step)
    (hℓ : 1 ≤ Csp*L₁) (hlog : Real.log (2+D) ≤ b*(Csp*L₁))
    (hInitCaps : ∀ z ∈ initial, PicardStartingCaps prior s z c (k₀*D) (f*lev) (w*D)) :
    let ℓ := Csp*L₁
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    (Channel.outputLaw prior s) (initial \ picardRetainedStart prior initial s h γ τ p ℓ N) ≤
      (N:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (SelectedMargins.rateCoeff f w c k₀ a P.margin)*
        ENNReal.ofReal (Real.exp (3-ℓ)) := by
  dsimp only
  have hd0 : 0 < D := by linarith only [hD]
  obtain ⟨hp,hMoment,hx,hxa⟩ := P.high_moment hℓ hlog
  obtain ⟨hbud,hbudD,hτ,hτh,hτp⟩ := SelectedMargins.paper_schedules hh hd0 hL₁ hsp
    P.amp_pos P.step_bound hl hd
  exact measure_picardRetainedStart_exception_of_selected_schedule prior initial hInitial
    s h γ _ _ _ N hprior hp hh.le hγ hγₛ hτ hτh hτp hlev hlevD hD hf hw hk₀ ha haf haK hc
    P.small hbud hbudD (by linarith only [hℓ]) hMoment hx hxa hInitCaps

/-- Absorb the nonuniform short-time exponential using the actual upstream
linear cap dependence `k₀≤kbar C_conf`. This leaves only `N·D·exp(−ℓ/2)`
for the later selected-visit receiver to sum; no conditional law is taken. -/
theorem measure_picardRetainedStart_exception_of_confidence_schedule
    (prior : Measure E) [IsProbabilityMeasure prior]
    (initial : Set E) (hInitial : MeasurableSet initial)
    (s h γ L₀ conf : ℝ) (N : ℕ) (hprior : MemLp id 2 prior)
    {lev D f w k₀ a b Csp c kbar : ℝ} (P : SelectedMargins.PaperSchedule f w c k₀ a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hk₀ : 0 < k₀) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (haK : 2*a^2 ≤ k₀) (hc : 0 < c) (hconf : 1 ≤ conf) (hL₀ : 1 ≤ L₀)
    (hl : (conf*L₀)*h*lev = P.step) (hd : (conf*L₀)*h*Real.sqrt D ≤ P.step)
    (hlog : Real.log (2+D) ≤ b*(Csp*(conf*L₀)))
    (hbar : 0 ≤ kbar) (hK : k₀ ≤ kbar*conf)
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff c*kbar+22) ≤ Csp)
    (hInitCaps : ∀ z ∈ initial, PicardStartingCaps prior s z c (k₀*D) (f*lev) (w*D)) :
    let ℓ := Csp*(conf*L₀)
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    (Channel.outputLaw prior s) (initial \ picardRetainedStart prior initial s h γ τ p ℓ N) ≤
      (N:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-ℓ/2)) := by
  dsimp only
  have hm : 0 ≤ SelectedMargins.meshCoeff c := by unfold SelectedMargins.meshCoeff; positivity
  have hsp1 : 1 ≤ Csp := by
    have hz : 0 ≤ (5/4)*SelectedMargins.meshCoeff c*kbar := by positivity
    linarith only [hz,hsp]
  have hsp0 : 0 < Csp := by linarith only [hsp1]
  have hL₁ : 1 ≤ conf*L₀ := by
    nlinarith only [mul_le_mul hconf hL₀ (by norm_num) (show 0 ≤ conf by linarith only [hconf])]
  have hℓ : 1 ≤ Csp*(conf*L₀) := by nlinarith only [mul_le_mul hsp1 hL₁ (by norm_num) hsp0.le]
  refine (measure_picardRetainedStart_exception_of_paper_schedule prior initial hInitial s h γ
    (conf*L₀) N hprior P hh hγ hγₛ hlev hlevD hD hf hw hk₀ ha haf haK hc
    (by linarith only [hL₁]) hsp0 hl hd hℓ hlog hInitCaps).trans ?_
  rw [mul_assoc ((N:ℝ≥0∞)*ENNReal.ofReal D), ← ENNReal.ofReal_mul' (Real.exp_nonneg _)]
  gcongr
  exact SelectedMargins.absorb_linear_cap hc hk₀.le P.margin_pos.le hbar hconf hL₀ hK hsp P.grid P.gauss

end SqrtDiffusion.Predictor.NovemberCausal
