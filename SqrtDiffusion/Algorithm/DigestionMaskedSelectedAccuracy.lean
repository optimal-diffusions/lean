import SqrtDiffusion.Algorithm.DigestionMaskedPredictorAccuracy
import SqrtDiffusion.Algorithm.DigestionNativeGoodDecision
import SqrtDiffusion.Predictor.NovemberSelectedPredictorRate

/-! The complement of the measured bad-tape event gives the physical
position and velocity of the full actual predictor, with the same cuts
and scales used in the probability estimate. -/

open MeasureTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 2000000 in
theorem masked_fullHorizon_accuracy_of_selected_good_tape
    (prior : Measure E) [IsProbabilityMeasure prior] (learned : ℝ × E → E)
    {D s h η c ε : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hh : 0 < h) (hη : 0 ≤ η) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    {m J r : ℕ} (hm : 0 < m) (hJ : 0 < J) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    {γ τ A F cStart K FStart W Ktube R₀ : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hA : 0 ≤ A) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2) (hF : 1 ≤ F)
    (hTime : h ≤ forwardMomentsTauStar cStart)
    (hTube : forwardMomentsConst cStart*(K+(h*A)^2) ≤ Ktube)
    (hSmall : (h*ε)*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuad : (h*ε)^2/(forwardMomentsExp cStart) ≤ 1)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hShort : 21*(3*F)*h ≤ 1/2)
    (hCache : Real.exp h*(ε/1024) ≤ ε/512)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (hFit : A*(1/2:ℝ)^r ≤ ε/256)
    (hStartup : (A/(γ*τ))*elapsedTime h m J m ≤ ε/512)
    (q : E × (Fin (fullHorizonPaidCount m J) → E))
    (hSource : PicardStartingCaps prior s q.1 cStart K FStart W)
    (hp2 : ExactFlowP2 prior (s := s) hD hmom hh q.1 γ τ A F)
    (hSmooth : ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := s) hD hmom hh.le q.1) (Icc 0 h)) :
    let d := learnedTapeData (J := J) s h η c hm hr learned
    let oracle := maskedFiniteNodal d.mesh s d.tilt (d.cache q.1) d.learned q.2
    let mesh := squareMesh h m J r hm hr
    let weights := squareWeights h m J r hm hr
    let cells := (J+1)*m
    let Y := glue mesh.time (causalPoint mesh weights q.1 (d.cache q.1) oracle) q.1 cells
    let Vpay := glue mesh.time (causalVelocity mesh weights q.1 (d.cache q.1) oracle) 0 cells
    let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
    q ∉ MaskedPredictorData.badRun d prior (ε/1024) (ε/256) (ENNReal.ofReal ((ε/256)^2)) (fullHorizonPaidCount m J) →
    (∀ t ∈ Icc 0 h, ‖Y t-exactElapsed prior hD hmom sh q.1 t‖ ≤ h*ε) ∧
    (∀ t ∈ Ioc 0 h, ‖Vpay t-exactElapsedVelocity prior hD hmom sh q.1 t‖ ≤ ε) := by
  dsimp only
  intro hGood
  let d := learnedTapeData (J := J) s h η c hm hr learned
  have hTests := MaskedPredictorData.tests_of_notMem_badRun d prior (ε/1024) (ε/256)
    (ENNReal.ofReal ((ε/256)^2)) q hGood
  have ht₀ : elapsedTime h m J m ≤ h/2 := by
    rw [SelectedPredictorMargins.elapsedTime_startup_eq hm]
    have hpow : (1/2:ℝ)^J ≤ 1/2 := by
      rw [show J = (J-1)+1 by omega,pow_succ]
      have H := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num) :
        (1/2:ℝ)^(J-1) ≤ 1) (by norm_num : (0:ℝ) ≤ 1/2)
      simpa only [one_mul] using H
    linarith only [mul_le_mul_of_nonneg_left hpow hh.le]
  have hPos : 42*(elapsedTime h m J m*(ε/256)+
      h*(ε/256+ε/256+ε/512+A*(1/2:ℝ)^r+ε/512)) ≤ h*ε := by
    have h := mul_le_mul_of_nonneg_right ht₀ (show 0 ≤ ε/256 by positivity)
    have hs := mul_le_mul_of_nonneg_left hFit hh.le
    nlinarith only [h,hs,mul_nonneg hh.le hε]
  have hMargin : (1+3*F*h)*(ε/256) ≤ ε/256+ε/256 := by
    have H := mul_le_mul_of_nonneg_right hShort (show 0 ≤ ε/256 by positivity)
    nlinarith only [H,hε]
  have hVel : max (ε/256)
      (21*(3*F*(h*ε)+(ε/256+ε/256)+ε/512+A*(1/2:ℝ)^r+ε/512)) ≤ ε := by
    have H := mul_le_mul_of_nonneg_right hShort hε
    apply max_le (by linarith)
    nlinarith only [H,hFit,hε]
  obtain ⟨hP,hV⟩ := actual_masked_fullHorizon_accuracy prior learned hD hmom
    hh hη hc hm hr0 hr hγ hτ hA hcStart hK hKtube hR₀ hKR hF
    (by positivity : 0 ≤ h*ε) (by positivity : 0 ≤ ε/512)
    (by positivity : 0 ≤ ε/256) (by positivity : 0 ≤ ε/256)
    (by positivity : 0 ≤ ε/256) hMargin
    hTime hTube hSmall hQuad hTail hShort hPos hCache hStencil q hSource hp2 hSmooth
    (by linarith only [hStartup]) hTests.1 (fun i _ => hTests.2 i)
  exact ⟨hP,fun t ht => (hV t ht).trans hVel⟩

end SqrtDiffusion.Algorithm.Digestion
