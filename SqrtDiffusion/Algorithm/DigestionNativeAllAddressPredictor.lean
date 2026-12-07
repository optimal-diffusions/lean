import SqrtDiffusion.Algorithm.DigestionNativeAllAddressReady
import SqrtDiffusion.Algorithm.DigestionNativePredictorWeightedBudget
import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudgetLedger

/-! All admissible candidates use the same retained/coherent event as the
native local Hellinger proof. This is the actual nominal predictor term
for the exact fixed-selector history's global first-failure ledger. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1200000 in
theorem Parameters.nativeCarriedPredictor_budget (p : Parameters) (d : ℕ) (g : p.GridSetup d)
    (prior : Measure V[d]) [IsProbabilityMeasure prior]
    (score : ℝ → V[d] → V[d]) (hScore : Measurable (Function.uncurry score))
    {Dprior conf L₀ bLog Csp cPic kt r₀ rL : ℝ}
    (hC : 0 ≤ Dprior)
    (hMom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1) (hca : 0 < p.Ca⁻¹)
    (P : SelectedMargins.PaperSchedule (32*(16+1)) (160*(16+1)) (1/32) (32*(16+1))
      (1/512) bLog Csp)
    (hconf : 1 ≤ conf) (hL₀ : 1 ≤ L₀) (hL₁ : 2 ≤ conf*L₀)
    (hlog : Real.log (2+4*(p.config d).D) ≤ bLog*(Csp*(conf*L₀)))
    (hsp : 2*((5/4)*SelectedMargins.meshCoeff (1/32)*(32*(16+1))+22) ≤ Csp)
    (hCP : bLog*Csp+2*SelectedMargins.picardSlackCoeff (1/32) (1/512) ≤ cPic)
    (hStep : (conf*L₀)*(4*(p.config d).sigma) = P.step)
    (Λ : PaperCommonLocalMargins p.Ca⁻¹ (1/512) 1 P.step kt r₀ rL p.Cclip)
    (hm : 0 < (p.config d).m) (hJ : 0 < (p.config d).Jp) (hr0 : 0 < (p.config d).r)
    (hr : 2*(p.config d).r^2 ≤ (p.config d).m)
    (hStencil : 8*((p.config d).r:ℝ)^2 ≤ (1/16)*((p.config d).m:ℝ))
    (hjCut : (1/2:ℝ)^(p.config d).Jp ≤ (1/16)*p.eta*Real.sqrt p.eta)
    (hrCut : (1/2:ℝ)^(p.config d).r ≤ 1*Real.sqrt p.eta)
    (hmargin : p.Ca⁻¹*p.eta*((p.config d).m:ℝ) ≤ 1)
    (err : ℝ≥0∞)
    (hMSE : ∀ u ∈ Icc (p.config d).a (p.config d).b,
      (∫⁻ z, learnedErrorSq prior (Function.uncurry (Oracle.normalizedField score))
        u z ∂Channel.outputLaw prior u) ≤ err) :
    let c := p.config d
    let N := p.gridCount d
    let J := p.scaleCount d
    let L₁ := conf*L₀
    let ell := Csp*L₁
    let KPic := Nat.ceil (cPic*L₁)
    let R := candidateRetainedSet (N := N) (J := J) prior c.a c.b (4*c.D) (16+1)
      (32*(16+1)) c.sigma (1/16) (P.amp*ell) ell KPic
    let np := fullHorizonPaidCount c.m c.Jp
    let e := fun (_ : Site N) (j : Level J) => Real.sqrt (c.eta*(4*c.sigma/c.stepAt N j))
    let G := c.predictorCoherentGood hm hr prior score (fun s j => e s j/1024)
      (fun s j => e s j/256) (fun s j => ENNReal.ofReal ((e s j/256)^2))
    ∀ (s : Site N) (j : Level J), Allowed N J s.val j.val →
      (((Channel.outputLaw prior (uniformClock c.a c.b s)).restrict (R s j)).prod (nativeNodalLaw d))
        (predictorBad (c.nativeRecorder score) G s j) ≤
      actualPredNum np L₁+ENNReal.ofReal (c.stepAt N j)*(actualTapeCoeff np L₁ c.eta P.step*err) := by
  intro c N J L₁ ell KPic R np e G s j ha
  rw [c.predictorBad_nativeRecorder_coherent_eq hm hr prior score _ _ _ s j]
  have hL₁₀ : 0 < L₁ := by linarith only [hL₁]
  obtain ⟨_,hL,hLD,hStep₁,hStepD,hStepη⟩ := p.proof_grid_overlay d g hL₁₀.le j
  have hD : 1 ≤ 4*c.D := by
    have H : 1 ≤ c.D := g.dimension
    linarith only [H]
  refine c.nativePredictorBad_selected_rate prior score hScore g.time g.count hη hca.le hL₁₀
    g.step hm hJ hr hmargin R s j ha hStep err hMSE ?_
  exact maskedTapeBad_on_candidateRetainedSet prior _ (Oracle.measurable_normalizedField hScore)
    (κ := 16+1) (f := 32*(16+1)) (γ := 1/16) (amp := 1/512) (kbar := 32*(16+1))
    (cj := 1/16) (cr := 1)
    hC hMom g.time g.count hη hη1
    hD (by norm_num) (by norm_num) (by norm_num) (by norm_num) hconf hL₀ hL₁ hca
    (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hconf]) hsp hlog hCP P
    hm hJ hr0 hr hStencil (by norm_num) (by norm_num) hjCut hrCut
    (by norm_num) (by norm_num) (by norm_num) Λ.kt_one Λ.r0_nonneg Λ.rL_nonneg s j ha
    hL hLD (hStep₁.trans hStep) (hStepD.trans hStep.le) (hStepη.trans hStep.le)
    Λ.step_one Λ.tube Λ.radialSquare Λ.forwardTime Λ.spatial Λ.quad Λ.predictorTilt Λ.predictorGauss
    Λ.radiusTail Λ.radiusCut Λ.radiusAnchor Λ.short Λ.shift Λ.localized

end SqrtDiffusion.Algorithm.Digestion
