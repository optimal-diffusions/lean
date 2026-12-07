import SqrtDiffusion.Algorithm.NovemberGridPaidReadyJoin
import SqrtDiffusion.Algorithm.NovemberPaperReadyMargins
import SqrtDiffusion.Predictor.NovemberSelectedPredictorGood

/-! The selected good tape controls the actual installed row using the same
stencil, cached score and paid values. No predictor error is introduced by
switching from the proof tape to the stored row. -/
open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

variable {N J d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2400000 in
theorem paperPaidRow_ready_of_selected_good_tape {a b : ℝ} (hab : a < b) (hN : 0 < N)
    (k : Addr N J) (radiusOf : Addr N J → ℝ) (score : ℝ → V → V)
    (prior : Measure V) [IsProbabilityMeasure prior]
    {Cprior η ca ε L L₁ D ch A f rL Cclip : ℝ}
    (hC : 0 ≤ Cprior) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Cprior)
    (hη : 0 < η) (hη1 : η < 1) (hca : 0 ≤ ca)
    (hL : 1 ≤ L) (hL₁ : 2 ≤ L₁) (hDim : 1 ≤ D) (hLD : L ≤ 2*D)
    (hA : 0 ≤ A) (hf : 1 ≤ f) (hch : ch ≤ 1/2)
    {m Jp r : ℕ} (hm : 0 < m) (hJp : 0 < Jp) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    {γ τ cStart K FStart W Ktube R₀ Kreg : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (hRadius : 2*(3*f+A+1/256) ≤ rL)
    (hTilt : 4*Real.exp 2*rL^2*ch ≤ 1/4)
    (hReg : (17+forwardMomentsExp cStart)*Ktube ≤ Kreg)
    (hCut : 8*Kreg/(forwardMomentsExp cStart/6) ≤ (rL*Real.sqrt D)^2)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/(forwardMomentsExp cStart/6)))*
      ((3*f+1)*Real.sqrt (2*Real.exp 2))+4*Real.exp 1*(3*f+A+1/256)+(3*f+1)) ≤ Cclip)
    (hPos : 0 < radiusOf k)
    (x : V × (Fin (fullHorizonPaidCount m Jp) → V)) :
    let h := gridPhysicalStep (N := N) a b k.2
    let s := uniformClock a b k.1
    let Frow := paperPaidRowPlan hab hN η ca m Jp r hm hr radiusOf score
    let data := paperPaidRowData (a := a) (b := b) η ca (Jp := Jp) hm hr score k
    let hh := gridPhysicalStep_pos hN hab k.2
    let e := Real.sqrt (η*L)
    let v := A*Real.sqrt L
    (L₁*h*L = ch) → (L₁*η*h*D ≤ ch) → (h ≤ 1) →
    (h ≤ forwardMomentsTauStar cStart) →
    (forwardMomentsConst cStart*(K+(h*v)^2) ≤ Ktube) →
    ((h*e)*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart))) →
    ((h*e)^2/(forwardMomentsExp cStart) ≤ 1) →
    (21*(3*(f*L))*h ≤ 1/2) →
    (Real.exp h*(e/1024) ≤ e/256) →
    (v*(1/2:ℝ)^r ≤ e/256) →
    ((v/(γ*τ))*elapsedTime h m Jp m ≤ e/256) →
    PicardStartingCaps prior s x.1 cStart K FStart W →
    ExactFlowP2 prior (s := s) hC hmom hh x.1 γ τ v (f*L) →
    ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := s) hC hmom hh.le x.1) (Icc 0 h) →
    x ∉ data.badRun prior (e/1024) (e/256) (ENNReal.ofReal ((e/256)^2)) (fullHorizonPaidCount m Jp) →
    (Cclip*e ≤ radiusOf k) →
    (h*(radiusOf k)^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000)) →
    Frow.Ready prior a b η ε (2+L₁) k x := by
  intro h s Frow data hh e v hstep hdim hone htime htube hsmall hquad hshort hcache hfit hstartup
    hsource hp2 hsmooth hgood hrow henergy
  have hF : 1 ≤ f*L := one_le_mul_of_one_le_of_one_le hf hL
  obtain ⟨ha,hd,hp,ht⟩ := paper_ready_margins_of_good_tape hh hη hη1.le hL hL₁ hDim hLD
    hA hf hch hstep hdim hRadius hTilt
  have hCache : Real.exp h*‖Frow.cache k x - Channel.posteriorMean prior s x.1‖ ≤ e/256 := by
    have H := ((data.notMem_badRun_iff_all_tests prior x (e/1024) (e/256)
      (ENNReal.ofReal ((e/256)^2))).mp hgood).1
    exact (mul_le_mul_of_nonneg_left H (Real.exp_nonneg _)).trans hcache
  have hAccuracy := fullHorizon_accuracy_of_selected_good_tape prior
    (Function.uncurry (Oracle.normalizedField score)) hC hmom hh hη.le hca (Real.sqrt_nonneg _)
    hm hJp hr0 hr hγ hτ (by positivity : 0 ≤ v) hcStart hK hKtube hR₀ hKR hF
    htime htube hsmall hquad hTail hshort hcache hStencil hfit hstartup x hsource hp2 hsmooth hgood
  have hR : 0 ≤ rL*Real.sqrt D := mul_nonneg (by linarith only [hRadius,hA,hf]) (Real.sqrt_nonneg _)
  exact Frow.ready_of_full_accuracy prior a b η ε (2+L₁) k x hC hmom rfl hh hone hη hη1
    (by linarith only [hL₁]) (by positivity : 0 ≤ v) hcStart hK hKtube hR₀ hKR hF
    htime htube hsmall hquad hTail hsource hp2 hPos
    (paperPaidRowPlan_mesh_terminal hab hN η ca m Jp r hm hr radiusOf score k).ge henergy
    hR hL (by linarith only [hf]) (by linarith only [hf,hA]) hReg
    (le_of_eq (by ring)) ha hd hp hCut ht hClip hrow hCache hAccuracy

end SqrtDiffusion.NovemberGridPadding.SinglePath
