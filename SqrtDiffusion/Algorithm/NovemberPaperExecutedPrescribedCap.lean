import SqrtDiffusion.Algorithm.NovemberPaperExecutedSameTapeCap
import SqrtDiffusion.Algorithm.NovemberImplementedCapHorizon

/-! Exact uncropped prescribed cap output. Numerical losses are paid only
for the effective finite horizon, by proved equality of the output laws. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ} {A W U : Type} [MeasurableSpace A] [MeasurableSpace W] [MeasurableSpace U]
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1500000 in
theorem paperExecuted_hellinger_at_prescribed_cap [MeasurableSpace.CountablyGenerated A]
    (F : ExecutedRowPlan d N J A) (prior : Measure V) [IsProbabilityMeasure prior]
    {D ξ δ η C ε pMom εsc Bbad L0 CB CE exc : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) (hξhi : ξ < 1)
    (hδ : 0 < δ) (hδhi : δ ≤ 1)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hN : 0 < N) (M : ℕ) (hη : 0 < η) (hη1 : η ≤ 1) (hpMom : 2 ≤ pMom) (hC : 512 ≤ C)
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
      (∑ s : Site N,if s.val < N then rawVisitLaw Dr pad P T (min M N) s (rawBadRow Dr G s) else 0) ≤
        ENNReal.ofReal Bbad)
    (hL0 : 1 ≤ L0)
    (hLength : executedEnd δ - executedStart D ξ ≤ L0)
    (hNum : ((min M N : ℕ):ℝ)*(180*Real.exp 1*(16:ℝ)^(-pMom)+4*ε) ≤ ξ^2)
    (hBad : Bbad ≤ ξ^2+CB*L0^6/η*(εsc^2))
    (hExc : exc ≤ ξ^2+CE*L0^6/η*(εsc^2))
    (hCap : let a := executedStart D ξ
      let b := executedEnd δ
      let hab : a ≤ b := by
        have h' := (paper_initialClock_lt_terminalClock hD hδ hδhi hξ hξhi).le
        dsimp only [a,b,executedStart,executedEnd]; linarith only [h']
      let P := analyticPanelGridLaw prior (by linarith only [hD] : 0 ≤ D) hm hη.le hab N
      let Dr := seededRound pick predict
      let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
      4*(P.prod T).real {v | siteRun Dr pad v (min M N) ≠ terminal N} ≤ 4*exc+8*ξ^2) :
    let a := executedStart D ξ
    let b := executedEnd δ
    let step := F.executedKernel a b η C ε score
      (fun k => F.measurable_readEndpoint a b η C ε score hscore k (hc k) (ho k))
    let runLaw := implLaw (seededReadout μ pick hPick) (seededReadout ν predict hPredict) pad step (stdGaussian V) M
    let _ : IsProbabilityMeasure (runLaw.map (capOutput M δ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_capOutput M δ).aemeasurable).mpr inferInstance
    squaredHellinger (gaussianVarianceTarget prior δ) (runLaw.map (capOutput M δ)) ≤
      38*ξ^2+(16*CB+4*CE+128)*L0^6/η*(εsc^2) := by
  intro a b step Q hProb
  have hMap : Q.map (capOutput M δ) =
      (implLaw (seededReadout μ pick hPick) (seededReadout ν predict hPredict) pad
        step (stdGaussian V) (min M N)).map (capOutput (min M N) δ) :=
    implLaw_map_capOutput_min (seededReadout μ pick hPick) (seededReadout ν predict hPredict)
      pad step (stdGaussian V) M δ
  have hEq (μ₁ μ₂ : Measure V) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
      (heq : μ₁ = μ₂) :
      squaredHellinger (gaussianVarianceTarget prior δ) μ₁ =
        squaredHellinger (gaussianVarianceTarget prior δ) μ₂ := by
    subst μ₂
    rfl
  let _ : IsProbabilityMeasure (Q.map (capOutput M δ)) := hProb
  let _ : IsProbabilityMeasure ((implLaw (seededReadout μ pick hPick) (seededReadout ν predict hPredict)
      pad step (stdGaussian V) (min M N)).map (capOutput (min M N) δ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_capOutput (min M N) δ).aemeasurable).mpr inferInstance
  rw [hEq _ _ hMap]
  exact paperExecuted_hellinger_of_same_tape_cap F prior hD hξ hξhi hδ hδhi hm hN (min M N)
    hη hη1 hpMom hC hε hεhi hB μ ν pick predict hPick hPredict pad score hscore
    hraw hc ho G hG hready hsite hL0 hLength hNum hBad hExc hCap

end SqrtDiffusion.NovemberGridPadding.SinglePath
