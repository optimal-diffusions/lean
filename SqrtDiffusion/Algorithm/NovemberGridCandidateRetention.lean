import SqrtDiffusion.Algorithm.NovemberGridRetainedGateLaw

/-! A concrete nominal certificate for the retained set at one physical
candidate start; reusable in the exact-history bad-count ledger. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Both retained Borel measurability and the nominal probability estimate
are consequences of the schedule on the actual P1/Frobenius starting set. -/
theorem confidence_source_retained_nominal
    (prior : Measure E) [IsProbabilityMeasure prior]
    (s h γ L₀ conf : ℝ) (KPic : ℕ) (hPrior : MemLp id 2 prior)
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
    let initial := picardSourceStartingSet prior s (κ*D) (f*lev)
    let ℓ := Csp*(conf*L₀)
    let p := Psch.amp*ℓ
    let τ := min h (1/(p*D))
    let retained := picardRetainedStart prior initial s h γ τ p ℓ (KPic+1)
    MeasurableSet retained ∧
      (Channel.outputLaw prior s) (initial \ retained) ≤
        ((KPic+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-ℓ/2)) := by
  dsimp only
  let initial := picardSourceStartingSet prior s (κ*D) (f*lev)
  let ℓ := Csp*(conf*L₀)
  let p := Psch.amp*ℓ
  let τ := min h (1/(p*D))
  let R := picardRetainedStart prior initial s h γ τ p ℓ (KPic+1)
  change MeasurableSet R ∧ (Channel.outputLaw prior s) (initial \ R) ≤ _
  have hInit : MeasurableSet initial := measurableSet_picardSourceStartingSet prior s _ _
  have hκD : 1 ≤ κ*D := one_le_mul_of_one_le_of_one_le hκ hD
  have hCaps : ∀ z ∈ initial, PicardStartingCaps prior s z (1/32) ((32*κ)*D) (f*lev) ((160*κ)*D) := by
    simpa only [mul_assoc] using picardStartingCaps_on_sourceStartingSet prior s (F := f*lev) hκD
  have haK : 2*amp^2 ≤ 32*κ := by
    have ha2 : amp^2 ≤ (1/360 : ℝ)^2 := (sq_le_sq₀ ha (by norm_num)).2 haf
    linarith only [ha2,hκ]
  have hCsp1 : 1 ≤ Csp := by
    have hz : 0 ≤ (5/4)*SelectedMargins.meshCoeff (1/32)*kbar := by
      unfold SelectedMargins.meshCoeff; positivity
    linarith only [hz,hsp]
  have hL₁ : 1 ≤ conf*L₀ := one_le_mul_of_one_le_of_one_le hconf hL₀
  have hℓ : 1 ≤ ℓ := one_le_mul_of_one_le_of_one_le hCsp1 hL₁
  obtain ⟨hp,hmoment,hx,hxa⟩ := Psch.high_moment hℓ hlog
  obtain ⟨hStep,_,hτ,hτh,_⟩ := SelectedMargins.paper_schedules hh
    (show 0 < D by linarith only [hD]) (show 0 < conf*L₀ by positivity)
    (show 0 < Csp by linarith only [hCsp1]) Psch.amp_pos Psch.step_bound hl hd
  refine ⟨?_,?_⟩
  · exact measurableSet_picardRetainedStart_of_selected_caps prior initial hInit
      s h γ τ p ℓ (KPic+1) hp hh.le hγ hγₛ hτ hτh hlev hlevD hD hf
      (by positivity) (by positivity) ha haf haK (by norm_num) Psch.small hStep
      (by linarith only [hℓ]) hmoment hx hxa hCaps
  · exact measure_picardRetainedStart_exception_of_confidence_schedule prior initial hInit
      s h γ L₀ conf (KPic+1) hPrior Psch hh hγ hγₛ hlev hlevD hD hf
      (by positivity) (by positivity) ha haf haK (by norm_num) hconf hL₀ hl hd hlog hbar hk hsp hCaps

end SqrtDiffusion.Predictor.NovemberCausal
