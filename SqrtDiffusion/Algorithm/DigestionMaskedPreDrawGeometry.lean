import SqrtDiffusion.Algorithm.DigestionMaskedPreDrawPosition
import SqrtDiffusion.Predictor.NovemberCausalPaidAccuracy
import SqrtDiffusion.Predictor.NovemberCausalExactFlowMoment
import SqrtDiffusion.Predictor.NovemberCausalP2Taylor
import SqrtDiffusion.Predictor.NovemberCausalPrefixGaussianGeometry
import SqrtDiffusion.Algorithm.NovemberGridActualPredictorTapeBudget

/-! A causal pre-draw query certificate for the actual finite tape, using
only the retained prior's carried P1/P2, the literal square mesh, and
explicit scalar margins. Both posterior and interpolation inputs are
derived; the current Gaussian tape coordinate is not in the hypothesis. -/

open MeasureTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Posterior SqrtDiffusion.Oracle
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 500000 in
theorem masked_fullHorizon_prefix_query_geometry_of_p2
    (prior : Measure E) [IsProbabilityMeasure prior] (learned : ℝ × E → E)
    {D s h η c : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hh : 0 < h) (hη : 0 ≤ η) (hc : 0 ≤ c) (hTilt : 0 < c*η*h)
    {m J r : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    {γ τ A F cStart K FStart W Ktube R₀ radius cacheCut cacheBudget σ locCut p Lq cq T R Kloc B startup : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hA : 0 ≤ A) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2) (hF : 1 ≤ F)
    (hRad : 0 ≤ radius) (hCB : 0 ≤ cacheBudget) (hσ : 0 ≤ σ) (hLocCut : 0 ≤ locCut)
    (hTime : h ≤ forwardMomentsTauStar cStart)
    (hTube : forwardMomentsConst cStart*(K+(h*A)^2) ≤ Ktube)
    (hSmall : radius*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuad : radius^2/(forwardMomentsExp cStart) ≤ 1)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hShort : 21*(3*F)*h ≤ 1/2)
    (hStartupPos : 0 ≤ startup)
    (hStartupSize : (A/(γ*τ))*elapsedTime h m J m+cacheBudget ≤ startup)
    (hStartupMargin : (1+(3*F)*h)*startup ≤ locCut+σ)
    (hBudget : 42*(elapsedTime h m J m*startup+
      h*(locCut+σ+cacheBudget+A*(1/2:ℝ)^r+cacheBudget)) ≤ radius)
    (hCache : Real.exp h*cacheCut ≤ cacheBudget)
    (hStencil : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (hShift : 2*(radius^2/(c*η*h))+2*(c*η*h)*(cacheBudget+A)^2 ≤ cq/Lq)
    (hTrace : c*η*h*(Ktube/(forwardMomentsExp cStart)) ≤ T)
    (hAnchor : cacheBudget+A+3*F*radius ≤ R)
    (hKLoc : (17+forwardMomentsExp cStart)*Ktube ≤ Kloc)
    (hLoc : 32*(1+1/(forwardMomentsExp cStart/6))*Real.sqrt (c*η*h*p)*
      (3*F+Real.exp (-(forwardMomentsExp cStart/6)*R^2/8)) ≤ B)
    (i : Fin (fullHorizonPaidCount m J)) (q : E × (Fin i.val → E)) :
    let d := learnedTapeData (J := J) s h η c hm hr learned
    let y := learnedTapeReference prior (s := s) (η := η) (c := c) hD hmom hh hm hr learned i q.1
    let x := MaskedPredictorData.pos d i.val q
    let β := d.anchor i.val q
    q ∈ tapePreceding (d.cacheStart prior cacheCut)
      (fun j : Fin (fullHorizonPaidCount m J) => MaskedPredictorData.bad d prior locCut (ENNReal.ofReal (σ^2)) j.val) i →
    PicardStartingCaps prior s q.1 cStart K FStart W →
    ExactFlowP2 prior (s := s) hD hmom hh q.1 γ τ A F →
    ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := s) hD hmom hh.le q.1) (Icc 0 h) →
    ‖queryComparisonShift d.tilt (x-y) β (Channel.posteriorMean prior (d.level i.val) y)‖^2 ≤ cq/Lq ∧
      d.tilt*Matrix.trace (channelCovarianceMatrix prior (d.level i.val) y) ≤ T ∧
      ‖β-Channel.posteriorMean prior (d.level i.val) x‖ ≤ R ∧
      Integrable (fun w => Real.exp ((forwardMomentsExp cStart/6)*
        ‖Channel.posteriorFluctuation prior (d.level i.val) x w‖^2))
        (Channel.posterior prior (d.level i.val) x) ∧
      (∫ w, Real.exp ((forwardMomentsExp cStart/6)*
        ‖Channel.posteriorFluctuation prior (d.level i.val) x w‖^2)
        ∂Channel.posterior prior (d.level i.val) x) ≤ Real.exp Kloc ∧
      likelihoodErrorScale prior (d.level i.val) d.tilt p (forwardMomentsExp cStart/6) R x ≤ B := by
  dsimp only
  intro hgood hSource hp2 hSmooth
  let d := learnedTapeData (J := J) s h η c hm hr learned
  let t := d.elapsed i.val
  let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
  let z := q.1
  let cached := d.cache z
  let y := exactElapsed prior hD hmom sh z t
  let x := MaskedPredictorData.pos d i.val q
  let v0 := Channel.posteriorMean prior s z
  let v := exactElapsedVelocity prior hD hmom sh z
  let f := exactCenteredVelocity prior hD hmom sh z
  have hi : s+t ∈ Icc s (s+h) := fullHorizon_paid_time_mem hh hm hr id
    (fun z => learned (s,z)) (fun t z => learned (t,z)) i
  have ht : t ∈ Icc 0 h := ⟨by linarith [hi.1],by linarith [hi.2]⟩
  have hy : y = learnedTapeReference prior (s := s) (η := η) (c := c) hD hmom hh hm hr learned i q.1 :=
    forcingExtension_of_mem sh _ hi
  have hTubeAt := exactElapsed_posterior_tube_of_p2 prior hD hmom hh z hp2 hSource hcStart hK hA hTime hTube
  have hMiss : ‖cached-v0‖ ≤ cacheCut := hgood.1
  have hCacheAt (u : ℝ) (hu : u ∈ Icc 0 h) : ‖Real.exp u • (cached-v0)‖ ≤ cacheBudget := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul (Real.exp_le_exp.mpr hu.2) hMiss (norm_nonneg _) (Real.exp_nonneg _)).trans hCache
  have hCenterAt (u : ℝ) (hu : u ∈ Icc 0 h) : ‖f u‖ ≤ A :=
    norm_exactCenteredVelocity_le_of_p2 prior hD hmom hh z hp2 hu
  have hStartTime : elapsedTime h m J m ≤ h := by
    have hstep := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hh hm J)
    have hm' : m ≤ (J+1)*m := by nlinarith
    exact (hstep.monotone hm').trans_eq (elapsedTime_terminal h J hm)
  have hStartup (u : ℝ) (hu : u ∈ Ioc 0 (elapsedTime h m J m)) :
      ‖Real.exp u • cached-v u‖ ≤ startup := by
    have hU : u ∈ Icc 0 h := ⟨hu.1.le,hu.2.trans hStartTime⟩
    have hi := norm_anchor_sub_exact_mean_le u cached v0 (v u) (hCacheAt u hU)
      (show ‖v u-Real.exp u • v0‖ ≤ ‖f u‖ from le_rfl)
    have hSmooth₂ : ContDiffOn ℝ 2
        (exactCenteredDisplacement prior (s := s) hD hmom hh.le z) (Icc 0 h) :=
      hSmooth.of_le (by exact_mod_cast (show 2 ≤ r+2 by omega))
    have hv := norm_exactCenteredVelocity_le_startup prior hD hmom hh z hγ hτ hA hp2 hSmooth₂ hU
    have hb : ‖f u‖ ≤ (A/(γ*τ))*elapsedTime h m J m :=
      hv.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
    exact hi.trans (by linarith only [hb,hStartupSize])
  have hiN : i.val+1 ≤ (J+1)*m := by
    have h := i.isLt
    unfold fullHorizonPaidCount at h
    omega
  have hFit (j : ℕ) (hj : j < i.val+1) (hj0 : m ≤ j) :=
    causal_cell_fit_of_exactFlowP2 prior hD hmom hh z hγ hτ hA hp2
      hm hr0 hr hj0 (hj.trans_le hiN) hStencil hSmooth
  have hPos : ‖x-y‖ ≤ radius := by
    exact masked_fullHorizon_preceding_physical_position prior hD hmom
      hh hη hc hσ hLocCut hRad hStartupPos (by positivity) hCB
      (forwardMomentsExp_pos hcStart) hKtube hR₀ hKR hF hSmall hQuad hTail
      hm hr hShort hBudget hCache hStartupMargin id (fun z => learned (s,z)) (fun t z => learned (t,z))
      i q hgood hTubeAt hStartup hFit
  have hExactAnchor : ‖d.anchor i.val q-Channel.posteriorMean prior (d.level i.val) y‖ ≤ cacheBudget+A :=
    norm_anchor_sub_exact_mean_le t cached v0 (v t) (hCacheAt t ht) (hCenterAt t ht)
  obtain ⟨hInt,hExp,hFrob⟩ := hTubeAt t ht
  have geom := query_geometry_of_exact_posterior_tube prior (d.level i.val) d.tilt p
    (forwardMomentsExp cStart) Ktube R₀ F radius (cacheBudget+A) Lq cq T R Kloc B
    hTilt (forwardMomentsExp_pos hcStart) hKtube hR₀ hKR hF hSmall hQuad hTail
    hShift hTrace hAnchor hKLoc hLoc y x (d.anchor i.val q) hPos hExactAnchor hInt hExp hFrob
  rw [hy] at geom
  exact geom

end SqrtDiffusion.Algorithm.Digestion
