import SqrtDiffusion.Algorithm.NovemberActualPaidTapeScoreClock
import SqrtDiffusion.Algorithm.DigestionActualPredictorBudget
import SqrtDiffusion.Predictor.NovemberSelectedPredictorScoreBudget

/-! The selected-scale predictor failure rate, on the actual recorded
Gaussian tape used in the bad-visit expectation. This adapter consumes
only the retained-tape bound already established by the predictor proof
and the manuscript's single marginal score-MSE bound, not separate MSE
assumptions at the shifted clocks. -/
open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 850000 in
theorem ProgramConfig.nativePredictorBad_selected_rate (p : ProgramConfig)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (score : ℝ → E → E) (hScore : Measurable (Function.uncurry score))
    (hab : p.a < p.b) (hN : 0 < N)
    (hη : 0 < p.eta) (hc : 0 ≤ p.Ca⁻¹) {L₁ ch : ℝ}
    (hL₁ : 0 < L₁) (hσh : 0 < p.sigma)
    (hm : 0 < p.m) (hJp : 0 < p.Jp)
    (hr : 2*p.r^2 ≤ p.m) (hmargin : p.Ca⁻¹*p.eta*(p.m : ℝ) ≤ 1)
    (sites : Site N → Level J → Set E) (s : Site N) (j : Level J)
    (hAllowed : Allowed N J s.val j.val) (hStep : L₁*(4*p.sigma) = ch)
    (errSq : ℝ≥0∞)
    (hMSE : ∀ u ∈ Icc p.a p.b,
      (∫⁻ z, learnedErrorSq prior (Function.uncurry (Oracle.normalizedField score))
        u z ∂Channel.outputLaw prior u) ≤ errSq) :
    let h := p.stepAt N j
    let L := 4*p.sigma/h
    let clock := uniformClock p.a p.b s
    let data := p.predictorData hm hr score (s,j)
    let np := fullHorizonPaidCount p.m p.Jp
    let eps := Real.sqrt (p.eta*L)
    let dc := ENNReal.ofReal 2 ^ (-L₁)
    let ds := ENNReal.ofReal (Real.exp (-L₁/2))
    let w := ENNReal.ofReal (Real.exp 2)
    let learned := Function.uncurry (Oracle.normalizedField score)
    let mse := fun u => ∫⁻ z, learnedErrorSq prior learned u z ∂Channel.outputLaw prior u
    let M := (Channel.outputLaw prior clock).restrict (sites s j)
    (M.prod (predictorTapeLaw p.m p.Jp))
      (MaskedPredictorData.badRun data prior (eps/1024) (eps/256)
        (ENNReal.ofReal ((eps/256)^2)) np) ≤ mse clock / ENNReal.ofReal ((eps/1024)^2) +
        ∑ i : Fin np, (if data.mesh.startup ≤ i.val+1 then
          (dc+ds+w*(mse (MaskedPredictorData.queriedLevel data i.val)/ENNReal.ofReal ((eps/256)^2))) else 0) →
    let scale := fun (_s : Site N) (j : Level J) =>
      Real.sqrt (p.eta*(4*p.sigma/p.stepAt N j))
    let pg := p.predictorActualGood hm hr prior score (fun s j => scale s j/1024)
      (fun s j => scale s j/256) (fun s j => ENNReal.ofReal ((scale s j/256)^2))
    (M.prod (nativeNodalLaw d)) (predictorBad (p.nativeRecorder score) pg s j) ≤
      (np:ℝ≥0∞)*(dc+ds) + ENNReal.ofReal h *
        ((ENNReal.ofReal (L₁/((1/1024:ℝ)^2*p.eta*ch)) +
          (np:ℝ≥0∞)*w*ENNReal.ofReal (L₁/((1/256:ℝ)^2*p.eta*ch)))*errSq) := by
  dsimp only
  intro hTape
  let h := p.stepAt N j
  let L := 4*p.sigma/h
  let clock := uniformClock p.a p.b s
  let data := p.predictorData hm hr score (s,j)
  let np := fullHorizonPaidCount p.m p.Jp
  let learned := Function.uncurry (Oracle.normalizedField score)
  let mse := fun u => ∫⁻ z, learnedErrorSq prior learned u z ∂Channel.outputLaw prior u
  have hh : 0 < h := p.stepAt_pos hab hN j
  have hL : 0 < L := div_pos (by positivity) hh
  have hFit : L₁*h*L = ch := by
    calc
      _ = L₁*(4*p.sigma) := by dsimp [L]; field_simp
      _ = _ := hStep
  obtain ⟨hCache,hPaid⟩ := learnedTapeData_scoreMSE_le prior learned hab hN s j hAllowed
    hη.le hc hm hJp hr hmargin errSq hMSE
  rw [p.predictorBad_nativeRecorder_eq_finite hm hr prior score hScore]
  let A := ENNReal.ofReal (L₁/((1/1024:ℝ)^2*p.eta*ch))
  let B := ENNReal.ofReal (L₁/((1/256:ℝ)^2*p.eta*ch))
  let w := ENNReal.ofReal (Real.exp 2)
  let dc := ENNReal.ofReal 2 ^ (-L₁)
  let ds := ENNReal.ofReal (Real.exp (-L₁/2))
  have hFactor (q : ℝ) : ENNReal.ofReal ((L₁*h)/(q^2*p.eta*ch)) =
      ENNReal.ofReal h * ENNReal.ofReal (L₁/(q^2*p.eta*ch)) := by
    rw [← ENNReal.ofReal_mul hh.le]
    congr 1
    ring
  have hs := selected_predictor_score_sum (qCache := (1/1024:ℝ)) (qNode := (1/256:ℝ))
    (mse clock) (fun i : Fin np => mse (MaskedPredictorData.queriedLevel data i.val))
    errSq (ENNReal.ofReal (Real.exp 2)) (ENNReal.ofReal 2 ^ (-L₁))
    (ENNReal.ofReal (Real.exp (-L₁/2))) hh hη hL hL₁ (by norm_num) (by norm_num)
    hFit hCache hPaid
  dsimp only at hs
  rw [hFactor (1/1024:ℝ),hFactor (1/256:ℝ)] at hs
  have hLedger : (ENNReal.ofReal h*A+(np:ℝ≥0∞)*w*(ENNReal.ofReal h*B))*errSq +
      (np:ℝ≥0∞)*(dc+ds) =
    (np:ℝ≥0∞)*(dc+ds)+ENNReal.ofReal h*((A+(np:ℝ≥0∞)*w*B)*errSq) := by ring
  change _ ≤ (np:ℝ≥0∞)*(dc+ds)+ENNReal.ofReal h*((A+(np:ℝ≥0∞)*w*B)*errSq)
  rw [← hLedger]
  let ε := Real.sqrt (p.eta*L)
  let cost := fun i : Fin np => dc+ds+w*(mse (MaskedPredictorData.queriedLevel data i.val)/
    ENNReal.ofReal ((ε/256)^2))
  have hBound := hTape.trans (show _ ≤ mse clock / ENNReal.ofReal ((ε/1024)^2) +
      ∑ i : Fin np, cost i by
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    dsimp only [cost]
    split_ifs
    · exact le_rfl
    · exact bot_le)
  refine hBound.trans ?_
  rw [show (1/1024:ℝ)*Real.sqrt (p.eta*L) = Real.sqrt (p.eta*L)/1024 by ring,
    show (1/256:ℝ)*Real.sqrt (p.eta*L) = Real.sqrt (p.eta*L)/256 by ring] at hs
  exact hs

end SqrtDiffusion.Algorithm.Digestion
