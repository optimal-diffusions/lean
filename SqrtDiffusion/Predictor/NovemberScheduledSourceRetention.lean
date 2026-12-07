import SqrtDiffusion.Predictor.NovemberSourceRetention
import SqrtDiffusion.Predictor.NovemberSelectedMassRate

/-! Nominal retention at a selected Picard level. The numerical premises of
`NovemberSourceRetention` are discharged by the normalized paper schedule;
this result takes the initial starting caps as inputs. -/
noncomputable section
open Set MeasureTheory SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The nominal measure lost in `N` retained Picard tests obeys the closed
bound `N·D·C·exp(3−ℓ)`, with the initial trace, Frobenius and fourth-moment
caps kept explicit. Use `N = K_Pic + 1` for tests including round zero. -/
theorem measure_picardRetainedStart_exception_of_selected_schedule
    (prior : Measure E) [IsProbabilityMeasure prior]
    (initial : Set E) (hInitial : MeasurableSet initial)
    (s h γ τ p ℓ : ℝ) (N : ℕ) (hprior : MemLp id 2 prior)
    {lev D f w k₀ a ρ c : ℝ}
    (hp : 4 ≤ p) (hh : 0 ≤ h) (hγ : 0 < γ) (hγₛ : γ ≤ 1/16)
    (hτ : 0 < τ) (hτh : τ ≤ h) (hτp : τ ≤ 1/(p*D))
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hk₀ : 0 < k₀) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (haK : 2*a^2 ≤ k₀) (hc : 0 < c) (hρ : SelectedMargins.StepSmall f w c ρ)
    (hbud : p*h*lev ≤ (4/5)*ρ) (hbudD : p*h*Real.sqrt D ≤ (4/5)*ρ)
    (hℓ : 0 ≤ ℓ) (hmoment : 6*(ℓ+1+Real.log (2+D)) ≤ p)
    (hx : ℓ/p ≤ 1/5120) (hxa : ℓ/p ≤ a^2/(11520*f))
    (hInitCaps : ∀ z ∈ initial, PicardStartingCaps prior s z c (k₀*D) (f*lev) (w*D)) :
    (Channel.outputLaw prior s) (initial \ picardRetainedStart prior initial s h γ τ p ℓ N) ≤
      (N:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (SelectedMargins.rateCoeff f w c k₀ a ρ)*
        ENNReal.ofReal (Real.exp (3-ℓ)) := by
  obtain ⟨hSmall,hAr,hG⟩ := SelectedMargins.gates_of_selected_schedule hp hh hγ.le hγₛ hτ.le hτh
    hlev hlevD hD hf hw hk₀ ha haf haK hc hρ hbud hℓ hmoment hx hxa
  have hp0 : 0 < p := by linarith only [hp]
  have hd0 : 0 < D := by linarith only [hD]
  have hl0 : 0 ≤ lev := by linarith only [hlev]
  have hf0 : 0 ≤ f := by linarith only [hf]
  have hb0 : 0 ≤ SelectedMargins.velCoeff f w * lev := by
    unfold SelectedMargins.velCoeff; positivity
  have hlabs : 0 ≤ SelectedMargins.absCoeff f w * lev := by
    unfold SelectedMargins.absCoeff; positivity
  have hmesh : 0 < (SelectedMargins.meshCoeff c*p*(k₀*D))⁻¹ := by
    unfold SelectedMargins.meshCoeff; positivity
  have hNominal := measure_picardRetainedStart_exception_of_source_caps prior initial hInitial
    s h γ τ p ℓ N hp hℓ hprior hh hγ hγₛ hτ
    (A := a*Real.sqrt lev) (Bv := SelectedMargins.velCoeff f w*lev)
    (Labs := SelectedMargins.absCoeff f w*lev) (F := f*lev) (W := w*D) (k := Real.sqrt lev)
    (ε := 1/2) (c := c) (K := k₀*D) (mesh := (SelectedMargins.meshCoeff c*p*(k₀*D))⁻¹)
    (by positivity) hb0 hlabs (by positivity) (Real.sqrt_nonneg lev)
    (by norm_num) (by norm_num) hc (by positivity) hmesh hAr hInitCaps hSmall
    hG.short hG.moment hG.amp hG.vel hG.abs hG.derivSmall hG.pairSmall hG.net
    hG.near hG.far hG.jac hG.weight
  exact hNominal.trans (SelectedMargins.nominal_scalar_rate (a := a) (ℓ := ℓ) N
    hp hh hγ.le hγₛ hτ.le hτh hτp hlev hD hf hw hk₀ hc hρ hbud hbudD)

end SqrtDiffusion.Predictor.NovemberCausal
