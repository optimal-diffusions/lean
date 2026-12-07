import SqrtDiffusion.Algorithm.NovemberGridExecutedCap
import SqrtDiffusion.Algorithm.NovemberPaperConfidenceLedger

/-! The implemented sampler's numerical and score terms with the exact timeout
left over, so the Hellinger accuracy and separate visit cap can be replayed
independently. The initial score clock is kept in the input range. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ} {A W U : Type} [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace U]
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1500000 in
theorem paperExecuted_hellinger_with_timeout [MeasurableSpace.CountablyGenerated A]
    (F : ExecutedRowPlan d N J A) (prior : Measure V) [IsProbabilityMeasure prior]
    {D ξ δ η C ε pMom εsc Bbad L0 CB : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) (hξhi : ξ < 1)
    (hδ : 0 < δ) (hδhi : δ ≤ 1)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hN : 0 < N) (m : ℕ) (hη : 0 < η) (hη1 : η ≤ 1) (hpMom : 2 ≤ pMom) (hC : 512 ≤ C)
    (hε : 0 < ε) (hεhi : ε < 1/4) (hB : 0 ≤ Bbad)
    (μ : Measure W) [IsProbabilityMeasure μ] (ν : Measure U) [IsProbabilityMeasure ν]
    (pick : State N V × W → Level J) (predict : (State N V × Level J) × U → A)
    (hPick : Measurable pick) (hPredict : Measurable predict) (pad : Draw J A)
    (score : ℝ → V → V) (hscore : Measurable (Function.uncurry score))
    (hraw : ∀ t ∈ Icc (executedStart D ξ) (executedEnd δ),
      ENNReal.ofReal (Oracle.noiseVariance t) *
        (∫⁻ x,ENNReal.ofReal (‖score (Oracle.noiseVariance t) x - Oracle.physicalScore prior t x‖^2)
          ∂Oracle.physicalOutputLaw prior t) ≤ ENNReal.ofReal (εsc^2))
    (hc : ∀ k,Measurable (F.cache k)) (ho : ∀ k j,Measurable (fun q : (V × A) × V => F.node k q.1 j q.2))
    (G : Site N → Level J → Set (V × A)) (hG : ∀ s j,MeasurableSet (G s j))
    (hready : ∀ k : Addr N J,k.1.val < N → ∀ x ∈ G k.1 k.2,
      admissible k.1 k.2 ∧ F.Ready prior (executedStart D ξ) (executedEnd δ) η ε pMom k x)
    (hsite : let a := executedStart D ξ
      let b := executedEnd δ
      let hab : a ≤ b := by
        have h' := (paper_initialClock_lt_terminalClock hD hδ hδhi hξ hξhi).le
        dsimp only [a,b,executedStart,executedEnd]; linarith only [h']
      let P := analyticPanelGridLaw prior (by linarith only [hD] : 0 ≤ D) hm hη.le hab N
      let Dr := seededRound pick predict
      let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
      (∑ s : Site N,if s.val < N then rawVisitLaw Dr pad P T m s (rawBadRow Dr G s) else 0) ≤
        ENNReal.ofReal Bbad)
    (hL0 : 1 ≤ L0)
    (hLength : executedEnd δ - executedStart D ξ ≤ L0)
    (hNum : (m:ℝ)*(180*Real.exp 1*(16:ℝ)^(-pMom)+4*ε) ≤ ξ^2)
    (hBad : Bbad ≤ ξ^2+CB*L0^6/η*(εsc^2)) :
    let a := executedStart D ξ
    let b := executedEnd δ
    let step := F.executedKernel a b η C ε score
      (fun k => F.measurable_readEndpoint a b η C ε score hscore k (hc k) (ho k))
    let runLaw := implLaw (seededReadout μ pick hPick) (seededReadout ν predict hPredict) pad step (stdGaussian V) m
    let _ : IsProbabilityMeasure (runLaw.map (capOutput m δ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_capOutput m δ).aemeasurable).mpr inferInstance
    let hab : a ≤ b := by
      have h' := (paper_initialClock_lt_terminalClock hD hδ hδhi hξ hξhi).le
      dsimp only [a,b,executedStart,executedEnd]; linarith only [h']
    let P := analyticPanelGridLaw prior (by linarith only [hD] : 0 ≤ D) hm hη.le hab N
    let Dr := seededRound pick predict
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    squaredHellinger (gaussianVarianceTarget prior δ) (runLaw.map (capOutput m δ)) ≤
      26*ξ^2+(16*CB+128)*L0^6/η*(εsc^2) +
        4*(P.prod T).real {v | siteRun Dr pad v m ≠ terminal N} := by
  dsimp only
  have ha : executedStart D ξ ≤ executedEnd δ := by
    have h' := (paper_initialClock_lt_terminalClock hD hδ hδhi hξ hξhi).le
    dsimp only [executedStart,executedEnd]; linarith only [h']
  have H := executedPanel_cappedPhysicalTarget_le F prior hD hξ hξhi hδ hδhi hm
    hN m hη hη1 hpMom hC hε hεhi hB μ ν pick predict hPick hPredict pad score hscore
    (fun t ht => hraw t ⟨ht.1.le,ht.2⟩) hc ho G hG hready hsite
  dsimp only at H
  exact paper_hellinger_with_timeout hη hη1 hL0 (sub_nonneg.mpr ha)
    hLength (sq_nonneg εsc) hNum hBad H

end SqrtDiffusion.NovemberGridPadding.SinglePath
