import SqrtDiffusion.Algorithm.NovemberGridPaidRowPlan
import SqrtDiffusion.Algorithm.NovemberGridGeneralDissipationReady
import SqrtDiffusion.Predictor.NovemberCausalPaidAccuracy
import SqrtDiffusion.Predictor.NovemberCausalTapePass

/-! Match the complement of the same full-tape bad event charged in the
first-failure proof to accuracy of the concrete paid row installed in the
physical endpoint kernel. -/
open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def paperPaidRowData {a b : ℝ} (η ca : ℝ)
    {m Jp r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (score : ℝ → V → V) (k : Addr N J) :=
  fullHorizonData (J := Jp) (uniformClock a b k.1)
    (gridPhysicalStep (N := N) a b k.2) η ca hm hr id
    (Oracle.normalizedField score (uniformClock a b k.1)) (Oracle.normalizedField score)

set_option maxHeartbeats 2500000 in
theorem paperPaidRow_accuracy_of_notMem_badRun {a b : ℝ} (hab : a < b) (hN : 0 < N)
    (k : Addr N J) (radiusOf : Addr N J → ℝ) (score : ℝ → V → V)
    (prior : Measure V) [IsProbabilityMeasure prior]
    {D η ca : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (hca : 0 ≤ ca) {m Jp r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    {γ τ A F cStart K FStart W Ktube R₀ radius cacheCut cacheBudget σ locCut startup : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hA : 0 ≤ A) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2) (hF : 1 ≤ F)
    (hRad : 0 ≤ radius) (hCB : 0 ≤ cacheBudget) (hσ : 0 ≤ σ) (hLocCut : 0 ≤ locCut)
    (hStartup₀ : 0 ≤ startup)
    (hSmall : radius*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuad : radius^2/(forwardMomentsExp cStart) ≤ 1)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (x : V × (Fin (fullHorizonPaidCount m Jp) → V)) :
    let h := gridPhysicalStep (N := N) a b k.2
    let s := uniformClock a b k.1
    let Frow := paperPaidRowPlan hab hN η ca m Jp r hm hr radiusOf score
    let data := paperPaidRowData (a := a) (b := b) η ca (Jp := Jp) hm hr score k
    let hh := gridPhysicalStep_pos hN hab k.2
    let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
    (h ≤ forwardMomentsTauStar cStart) →
    (forwardMomentsConst cStart*(K+(h*A)^2) ≤ Ktube) →
    (21*(3*F)*h ≤ 1/2) →
    (42*(elapsedTime h m Jp m*startup+
      h*(locCut+σ+cacheBudget+A*(1/2:ℝ)^r+cacheBudget)) ≤ radius) →
    (Real.exp h*cacheCut ≤ cacheBudget) →
    PicardStartingCaps prior s x.1 cStart K FStart W →
    ExactFlowP2 prior (s := s) hD hmom hh x.1 γ τ A F →
    ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := s) hD hmom hh.le x.1) (Icc 0 h) →
    ((A/(γ*τ))*elapsedTime h m Jp m+cacheBudget ≤ startup) →
    x ∉ data.badRun prior cacheCut locCut (ENNReal.ofReal (σ^2)) (fullHorizonPaidCount m Jp) →
    let Y := glue (Frow.mesh k).time
      (causalPoint (Frow.mesh k) (Frow.weights k) x.1 (Frow.cache k x) (Frow.node k x)) x.1 (Frow.cells k)
    let Vpay := glue (Frow.mesh k).time
      (causalVelocity (Frow.mesh k) (Frow.weights k) x.1 (Frow.cache k x) (Frow.node k x)) 0 (Frow.cells k)
    Real.exp h * ‖Frow.cache k x - Channel.posteriorMean prior s x.1‖ ≤ cacheBudget ∧
    (∀ t ∈ Icc 0 h, ‖Y t-exactElapsed prior hD hmom sh x.1 t‖ ≤ radius) ∧
    (∀ t ∈ Ioc 0 h, ‖Vpay t-exactElapsedVelocity prior hD hmom sh x.1 t‖ ≤
      max startup (21*(3*F*radius+(locCut+σ)+cacheBudget+A*(1/2:ℝ)^r+cacheBudget))) := by
  intro h s Frow data hh sh hTime hTube hShort hBudget hCache hSource hp2 hSmooth hStart hGood
  obtain ⟨hc,hall⟩ := (data.notMem_badRun_iff_all_tests prior x cacheCut locCut
    (ENNReal.ofReal (σ^2))).mp hGood
  refine ⟨(mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)).trans hCache, ?_⟩
  exact fullHorizon_accuracy_of_paid_tests prior
    (Function.uncurry (Oracle.normalizedField score)) hD hmom hh hη hca hm hr0 hr hγ hτ hA
    hcStart hK hKtube hR₀ hKR hF hRad hCB hσ hLocCut hStartup₀ hTime hTube hSmall hQuad hTail
    hShort hBudget hCache hStencil x hSource hp2 hSmooth hStart hc hall

set_option maxHeartbeats 2500000 in
theorem paperPaidRow_ready_of_notMem_badRun {a b : ℝ} (hab : a < b) (hN : 0 < N)
    (k : Addr N J) (radiusOf : Addr N J → ℝ) (score : ℝ → V → V)
    (prior : Measure V) [IsProbabilityMeasure prior]
    {D η ca ε pMom : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hη : 0 < η) (hη1 : η < 1) (hca : 0 ≤ ca) {m Jp r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    {γ τ A F cStart K FStart W Ktube R₀ radius cacheCut cacheBudget σ locCut startup : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hA : 0 ≤ A) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2) (hF : 1 ≤ F)
    (hRad : 0 ≤ radius) (hCB : 0 ≤ cacheBudget) (hσ : 0 ≤ σ) (hLocCut : 0 ≤ locCut)
    (hStartup₀ : 0 ≤ startup)
    (hSmall : radius*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuad : radius^2/(forwardMomentsExp cStart) ≤ 1)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    {Kreg R L Ac Bc Dc Cclip : ℝ}
    (hR : 0 ≤ R) (hL : 1 ≤ L) (hAc : 0 ≤ Ac) (hBc : 0 ≤ Bc)
    (hReg : (17+forwardMomentsExp cStart)*Ktube ≤ Kreg)
    (hDiff : 3*F ≤ Ac*L)
    (hAnchor : 3*F*radius+A+cacheBudget ≤ min R (Bc*Real.sqrt L))
    (hDef : 3*F*radius+max startup (21*(3*F*radius+(locCut+σ)+cacheBudget+
      A*(1/2:ℝ)^r+cacheBudget)) ≤ Dc*Real.sqrt (η*L))
    (hp : 2 ≤ pMom)
    (hcut : 8*Kreg/(forwardMomentsExp cStart/6) ≤ R^2)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/(forwardMomentsExp cStart/6)))*
      ((Ac+1)*Real.sqrt (2*Real.exp 2))+4*Real.exp 1*Bc+Dc) ≤ Cclip)
    (hRow : Cclip*Real.sqrt (η*L) ≤ radiusOf k)
    (hPos : 0 < radiusOf k)
    (x : V × (Fin (fullHorizonPaidCount m Jp) → V)) :
    let h := gridPhysicalStep (N := N) a b k.2
    let s := uniformClock a b k.1
    let Frow := paperPaidRowPlan hab hN η ca m Jp r hm hr radiusOf score
    let data := paperPaidRowData (a := a) (b := b) η ca (Jp := Jp) hm hr score k
    let hh := gridPhysicalStep_pos hN hab k.2
    (h ≤ forwardMomentsTauStar cStart) →
    (forwardMomentsConst cStart*(K+(h*A)^2) ≤ Ktube) →
    (21*(3*F)*h ≤ 1/2) →
    (42*(elapsedTime h m Jp m*startup+
      h*(locCut+σ+cacheBudget+A*(1/2:ℝ)^r+cacheBudget)) ≤ radius) →
    (Real.exp h*cacheCut ≤ cacheBudget) →
    PicardStartingCaps prior s x.1 cStart K FStart W →
    ExactFlowP2 prior (s := s) hD hmom hh x.1 γ τ A F →
    ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := s) hD hmom hh.le x.1) (Icc 0 h) →
    ((A/(γ*τ))*elapsedTime h m Jp m+cacheBudget ≤ startup) →
    x ∉ data.badRun prior cacheCut locCut (ENNReal.ofReal (σ^2)) (fullHorizonPaidCount m Jp) →
    (h ≤ 1) →
    (pMom*h*L ≤ 1) →
    ((2*Real.exp 2)*η*h*pMom*R^2 ≤ 1/4) →
    (h*(radiusOf k)^2/(2*η) ≤ Corrector.November.boundedLossEnergyThreshold (ε/1000)) →
    Frow.Ready prior a b η ε pMom k x := by
  intro h s Frow data hh hTime hTube hShort hBudget hCache hSource hp2 hSmooth hStart hGood
    hh₁ hpar hsmallC hEnergy
  obtain ⟨hCached,hAccuracy⟩ := paperPaidRow_accuracy_of_notMem_badRun hab hN k radiusOf score prior
    hD hmom hη.le hca hm hr0 hr hγ hτ hA hcStart hK hKtube hR₀ hKR hF hRad hCB hσ hLocCut
    hStartup₀ hSmall hQuad hTail hStencil x hTime hTube hShort hBudget hCache hSource hp2 hSmooth hStart hGood
  exact Frow.ready_of_full_accuracy prior a b η ε pMom k x hD hmom rfl hh hh₁ hη hη1 hp hA hcStart
    hK hKtube hR₀ hKR hF hTime hTube hSmall hQuad hTail hSource hp2 hPos
    (paperPaidRowPlan_mesh_terminal hab hN η ca m Jp r hm hr radiusOf score k).ge hEnergy
    hR hL hAc hBc hReg hDiff hAnchor hDef hpar hcut hsmallC hClip hRow hCached hAccuracy

end SqrtDiffusion.NovemberGridPadding.SinglePath
