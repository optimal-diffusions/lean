import SqrtDiffusion.Algorithm.NovemberActualPaidTapeScoreClock
import SqrtDiffusion.Algorithm.NovemberGridRecordedPredictorTape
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

namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J : ℕ} {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem recordedPredictorBad_selected_rate
    (prior : Measure E) [IsProbabilityMeasure prior] (learned : ℝ × E → E)
    {a b η c L₁ ch σh : ℝ} (hab : a < b) (hN : 0 < N)
    (hη : 0 < η) (hc : 0 ≤ c) (hL₁ : 0 < L₁) (hσh : 0 < σh)
    {m Jp r : ℕ} (hm : 0 < m) (hJp : 0 < Jp)
    (hr : 2*r^2 ≤ m) (hmargin : c*η*(m : ℝ) ≤ 1)
    (sites : Site N → Level J → Set E) (s : Site N) (j : Level J)
    (hAllowed : Allowed N J s.val j.val) (hStep : L₁*(4*σh) = ch)
    (errSq : ℝ≥0∞)
    (hMSE : ∀ u ∈ Icc a b,
      (∫⁻ z, learnedErrorSq prior learned u z ∂Channel.outputLaw prior u) ≤ errSq) :
    let hf := (b-a)/(N:ℝ)
    let h := step hf j.val
    let L := 4*σh/h
    let clock := uniformClock a b s
    let data := learnedTapeData (J := Jp) clock h η c hm hr learned
    let np := fullHorizonPaidCount m Jp
    let eps := Real.sqrt (η*L)
    let dc := ENNReal.ofReal 2 ^ (-L₁)
    let ds := ENNReal.ofReal (Real.exp (-L₁/2))
    let w := ENNReal.ofReal (Real.exp 2)
    let mse := fun u => ∫⁻ z, learnedErrorSq prior learned u z ∂Channel.outputLaw prior u
    let M := ((Channel.outputLaw prior clock).restrict (sites s j)).prod (predictorTapeLaw m Jp)
    M (data.badRun prior (eps/1024) (eps/256) (ENNReal.ofReal ((eps/256)^2)) np) ≤
      mse clock / ENNReal.ofReal ((eps/1024)^2) +
        ∑ i : Fin np, (dc+ds+w*(mse (data.queriedLevel i.val)/ENNReal.ofReal ((eps/256)^2))) →
    let scale := fun (_s : Site N) (j : Level J) =>
      Real.sqrt (η*(4*σh/step hf j.val))
    let pg := gridPredictorTapeGood (Jp := Jp) prior a b η c hm hr learned
      (fun s j => scale s j/1024) (fun s j => scale s j/256)
      (fun s j => ENNReal.ofReal ((scale s j/256)^2))
    M (predictorBad recordPredictorTape pg s j) ≤
      (np:ℝ≥0∞)*(dc+ds) + ENNReal.ofReal h *
        ((ENNReal.ofReal (L₁/((1/1024:ℝ)^2*η*ch)) +
          (np:ℝ≥0∞)*w*ENNReal.ofReal (L₁/((1/256:ℝ)^2*η*ch)))*errSq) := by
  dsimp only
  intro hTape
  let hf := (b-a)/(N:ℝ)
  let h := step hf j.val
  let L := 4*σh/h
  let clock := uniformClock a b s
  let data := learnedTapeData (J := Jp) clock h η c hm hr learned
  let np := fullHorizonPaidCount m Jp
  let mse := fun u => ∫⁻ z, learnedErrorSq prior learned u z ∂Channel.outputLaw prior u
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hh : 0 < h := step_pos (div_pos (sub_pos.mpr hab) hN') _
  have hL : 0 < L := div_pos (by positivity) hh
  have hFit : L₁*h*L = ch := by
    calc
      _ = L₁*(4*σh) := by dsimp [L]; field_simp
      _ = _ := hStep
  obtain ⟨hCache,hPaid⟩ := learnedTapeData_scoreMSE_le prior learned hab hN s j hAllowed
    hη.le hc hm hJp hr hmargin errSq hMSE
  rw [predictorBad_recordPredictorTape_eq]
  let A := ENNReal.ofReal (L₁/((1/1024:ℝ)^2*η*ch))
  let B := ENNReal.ofReal (L₁/((1/256:ℝ)^2*η*ch))
  let w := ENNReal.ofReal (Real.exp 2)
  let dc := ENNReal.ofReal 2 ^ (-L₁)
  let ds := ENNReal.ofReal (Real.exp (-L₁/2))
  have hFactor (q : ℝ) : ENNReal.ofReal ((L₁*h)/(q^2*η*ch)) =
      ENNReal.ofReal h * ENNReal.ofReal (L₁/(q^2*η*ch)) := by
    rw [← ENNReal.ofReal_mul hh.le]
    congr 1
    ring
  have hs := selected_predictor_score_sum (qCache := (1/1024:ℝ)) (qNode := (1/256:ℝ))
    (mse clock) (fun i : Fin np => mse (data.queriedLevel i.val))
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
  refine hTape.trans ?_
  rw [show (1/1024:ℝ)*Real.sqrt (η*L) = Real.sqrt (η*L)/1024 by ring,
    show (1/256:ℝ)*Real.sqrt (η*L) = Real.sqrt (η*L)/256 by ring] at hs
  exact hs

end SqrtDiffusion.NovemberGridPadding.SinglePath
