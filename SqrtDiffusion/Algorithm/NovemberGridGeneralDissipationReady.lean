import SqrtDiffusion.Algorithm.NovemberGridExecutedPanel
import SqrtDiffusion.Corrector.NovemberFullAccuracyResidual

/-! General-dissipation receiver for the exact physical position/velocity
certificate of the full paid predictor. -/
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Posterior SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.ExecutedRowPlan
variable {N J d : ℕ} {T : Type}
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1800000 in
theorem ready_of_full_accuracy
    (F : ExecutedRowPlan d N J T) (prior : Measure V) [IsProbabilityMeasure prior]
    (a b η ε pMom : ℝ) (k : Addr N J) (x : V × T)
    {D h γ τ A Frob cStart K FStart W Ktube R₀ rX rV cacheErr : ℝ}
    (hD : 0 ≤ D) (hMoment : (∫⁻ u, ENNReal.ofReal (‖u‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hhEq : gridPhysicalStep (N := N) a b k.2 = h)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hη : 0 < η) (hη₁ : η < 1)
    (hp : 2 ≤ pMom) (hA : 0 ≤ A) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2) (hF : 1 ≤ Frob)
    (hTime : h ≤ forwardMomentsTauStar cStart)
    (hTube : forwardMomentsConst cStart*(K+(h*A)^2) ≤ Ktube)
    (hSmall : rX*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuad : rX^2/(forwardMomentsExp cStart) ≤ 1)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hSource : PicardStartingCaps prior (uniformClock a b k.1) x.1 cStart K FStart W)
    (hp2 : ExactFlowP2 prior (s := uniformClock a b k.1) hD hMoment hh x.1 γ τ A Frob)
    (hCovRadius : 0 < F.radius k)
    (hCover : h ≤ (F.mesh k).time (F.cells k))
    (hEnergy : h*(F.radius k)^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000))
    {Kreg R L Ac Bc Dc Cclip : ℝ}
    (hR : 0 ≤ R) (hL : 1 ≤ L) (hAc : 0 ≤ Ac) (hBc : 0 ≤ Bc)
    (hReg : (17+forwardMomentsExp cStart)*Ktube ≤ Kreg)
    (hDiff : 3*Frob ≤ Ac*L)
    (hAnchor : 3*Frob*rX+A+cacheErr ≤ min R (Bc*Real.sqrt L))
    (hDef : 3*Frob*rX+rV ≤ Dc*Real.sqrt (η*L))
    (hpar : pMom*h*L ≤ 1)
    (hcut : 8*Kreg/(forwardMomentsExp cStart/6) ≤ R^2)
    (hsmallC : (2*Real.exp 2)*η*h*pMom*R^2 ≤ 1/4)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/(forwardMomentsExp cStart/6)))*
      ((Ac+1)*Real.sqrt (2*Real.exp 2))+4*Real.exp 1*Bc+Dc) ≤ Cclip)
    (hRow : Cclip*Real.sqrt (η*L) ≤ F.radius k)
    (hCache : Real.exp h*‖F.cache k x - Channel.posteriorMean prior (uniformClock a b k.1) x.1‖ ≤ cacheErr)
    (hGood : let s := uniformClock a b k.1
      let y := glue (F.mesh k).time (causalPoint (F.mesh k) (F.weights k) x.1 (F.cache k x) (F.node k x)) x.1 (F.cells k)
      let vel := glue (F.mesh k).time (causalVelocity (F.mesh k) (F.weights k) x.1 (F.cache k x) (F.node k x)) 0 (F.cells k)
      let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
      (∀ t ∈ Icc 0 h, ‖y t-exactElapsed prior hD hMoment sh x.1 t‖ ≤ rX) ∧
      (∀ t ∈ Ioc 0 h, ‖vel t-exactElapsedVelocity prior hD hMoment sh x.1 t‖ ≤ rV)) :
    F.Ready prior a b η ε pMom k x := by
  unfold Ready
  rw [hhEq]
  dsimp only
  refine ⟨hCovRadius,hCover,hEnergy,?_⟩
  let s := uniformClock a b k.1
  let Y := glue (F.mesh k).time (causalPoint (F.mesh k) (F.weights k) x.1 (F.cache k x) (F.node k x)) x.1 (F.cells k)
  let Vpay := glue (F.mesh k).time (causalVelocity (F.mesh k) (F.weights k) x.1 (F.cache k x) (F.node k x)) 0 (F.cells k)
  let cache := F.cache k x
  exact computedResidual_section_moment_of_full_accuracy prior s η pMom (F.radius k) x.1 cache Y Vpay
    hD hMoment hh hh₁ hη hη₁ hp hA hcStart hK hKtube hR₀ hKR hF hTime hTube
    hSmall hQuad hTail hSource hp2 hR hL hAc hBc hReg hDiff hAnchor hDef hpar
    hcut hsmallC hClip hRow hCache hGood

end SqrtDiffusion.NovemberGridPadding.SinglePath.ExecutedRowPlan
