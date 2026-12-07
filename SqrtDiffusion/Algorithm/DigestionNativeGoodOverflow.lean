import SqrtDiffusion.Algorithm.DigestionCoherentPredictorGood
import SqrtDiffusion.Algorithm.DigestionMaskedSelectedAccuracy
import SqrtDiffusion.Algorithm.DigestionNativeOverflowTube
import SqrtDiffusion.Algorithm.NovemberPaperReadyMargins
import SqrtDiffusion.Algorithm.DigestionAddressedRow
import SqrtDiffusion.Predictor.NovemberPaperSourceRetention

/-! Same-label deterministic good-tape bounds imply the true Gaussian
overflow used by the executed addressed corrector, with the actual stored
anchor. Both positive dissipations and exactly η=1 use this receiver. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Posterior
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

variable {d N J : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1400000 in
theorem ProgramConfig.nativeGood_overflow (c : ProgramConfig)
    (hab : c.a < c.b) (hN : 0 < N) (hm : 0 < c.m) (hJ : 0 < c.Jp)
    (hr0 : 0 < c.r) (hr : 2*c.r^2 ≤ c.m)
    (prior : Measure V) [IsProbabilityMeasure prior] (score : ℝ → V → V)
    {Dprior D L₁ ch a f rL cStart K FStart W Ktube R₀ γ τ : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hmom : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hη : 0 < c.eta) (hη1 : c.eta ≤ 1) (hca : 0 ≤ c.Ca⁻¹)
    (hL₁ : 2 ≤ L₁) (hDim : 1 ≤ D) (hA : 0 ≤ a) (hf : 1 ≤ f) (hch : ch ≤ 1/2)
    (hγ : 0 < γ) (hτ : 0 < τ) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hStencil : 8*(c.r:ℝ)^2 ≤ γ*(c.m:ℝ))
    (hRadius : 2*(3*f+a+1/256) ≤ rL)
    (hTilt : 4*Real.exp 2*rL^2*ch ≤ 1/4)
    (hCut : 8*((17+forwardMomentsExp cStart)*Ktube)/(forwardMomentsExp cStart/6)
      ≤ (rL*Real.sqrt D)^2)
    (hClip0 : 0 < c.Cclip)
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/(forwardMomentsExp cStart/6)))*
      ((3*f+1)*Real.sqrt (2*Real.exp 2))+4*Real.exp 1*(3*f+a+1/256)+(3*f+1)) ≤ c.Cclip)
    (s : Site N) (j : Level J) (l : VisitLabels d) :
    let h := c.stepAt N j
    let z := l.1
    let t := uniformClock c.a c.b s
    let L := 4*c.sigma/h
    let e := Real.sqrt (c.eta*L)
    let hh := c.stepAt_pos hab hN j
    let cut := fun (_ : Site N) (j : Level J) => Real.sqrt (c.eta*(4*c.sigma/(c.stepAt N j)))
    let p := 2+L₁
    let x := c.readyAt (d := d) hm hr (s,j)
    let path := computedGuidePath x.mesh x.weights (x.z l) (x.cache l) (x.node score l)
      (c.readyAt_clock_zero (d := d) hm hr (s,j))
      (c.readyAt_clock_strict (d := d) hab hN hm hr (s,j)) x.mweight
      (Nat.mul_pos (Nat.succ_pos _) hm) hη.le hη1 hh.le (c.readyAt_clock_end (d := d) hm hr (s,j)).ge
    let G := ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map (affineReference hh.le hη.le path)
    let force := x.force score c.eta l
    let O := exactClippingOverflow c.eta (c.localRadius h) (fun u y => force u-c.eta • y)
      (scoreResidual c.eta force (fun u y => Channel.posteriorMean prior (t+u) y))
    1 ≤ L → L ≤ 2*D → L₁*h*L = ch → L₁*c.eta*h*D ≤ ch → h ≤ 1 →
    h ≤ forwardMomentsTauStar cStart →
    forwardMomentsConst cStart*(K+(h*(a*Real.sqrt L))^2) ≤ Ktube →
    (h*e)*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)) →
    (h*e)^2/(forwardMomentsExp cStart) ≤ 1 →
    21*(3*(f*L))*h ≤ 1/2 →
    Real.exp h*(e/1024) ≤ e/512 →
    (a*Real.sqrt L)*(1/2:ℝ)^c.r ≤ e/256 →
    ((a*Real.sqrt L)/(γ*τ))*elapsedTime h c.m c.Jp c.m ≤ e/512 →
    PicardStartingCaps prior t z cStart K FStart W →
    ExactFlowP2 prior (s := t) hDprior hmom hh z γ τ (a*Real.sqrt L) (f*L) →
    ContDiffOn ℝ ((c.r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := t) hDprior hmom hh.le z) (Icc 0 h) →
    l ∈ c.predictorCoherentGood hm hr prior score (fun s j => cut s j/1024)
      (fun s j => cut s j/256) (fun s j => ENNReal.ofReal ((cut s j/256)^2)) s j →
    Integrable O G ∧ (∫ v,O v ∂G) ≤ 4*c.Cclip^2*c.sigma*(16:ℝ)^(-p) := by
  intro h z t L e hh cut p x path G force O hL hLD hstep hdim hone htime htube hsmall hquad
    hshort hcache hfit hstartup hsource hp2 hsmooth hgood
  let learned := Function.uncurry (Oracle.normalizedField score)
  let data := c.predictorData hm hr score (s,j)
  let q := (z, cropLeft (fullHorizonPaidCount c.m c.Jp) l.2.2)
  let U := forwardMomentsExp cStart
  let R := rL*Real.sqrt D
  let Kreg := (17+U)*Ktube
  let A := a*Real.sqrt L
  let F := f*L
  have hsb : t ≤ t+h := le_add_of_nonneg_right hh.le
  let y := exactElapsed prior hDprior hmom hsb z
  let v := exactElapsedVelocity prior hDprior hmom hsb z
  let O₀ := maskedFiniteNodal data.mesh t data.tilt (data.cache z) data.learned q.2
  let point := glue x.mesh.time (causalPoint x.mesh x.weights z (x.cache l) O₀) z x.cells
  let vel := glue x.mesh.time (causalVelocity x.mesh x.weights z (x.cache l) O₀) 0 x.cells
  have hU : 0 < U := forwardMomentsExp_pos hcStart
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le hf hL
  have hR : 0 ≤ R := mul_nonneg (by linarith only [hRadius,hA,hf]) (Real.sqrt_nonneg _)
  have hreg : 1 ≤ Kreg := one_le_mul_of_one_le_of_one_le (by linarith only [hU]) hKtube
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hTest : q ∉ MaskedPredictorData.badRun data prior (e/1024) (e/256)
      (ENNReal.ofReal ((e/256)^2)) (fullHorizonPaidCount c.m c.Jp) := hgood.2
  have hCached : x.cache l = data.cache z := hgood.1
  have hAcc := masked_fullHorizon_accuracy_of_selected_good_tape prior learned
    hDprior hmom hh hη.le hca (Real.sqrt_nonneg _) hm hJ hr0 hr hγ hτ hA₀ hcStart
    hK hKtube hR₀ hKR hF htime htube hsmall hquad hTail hshort hcache hStencil hfit hstartup
    q hsource hp2 hsmooth hTest
  have hPos : ∀ u ∈ Icc 0 h, ‖point u-y u‖ ≤ h*e := by
    unfold point
    rw [hCached]
    exact hAcc.1
  have hVel : ∀ u ∈ Ioc 0 h, ‖vel u-Channel.posteriorMean prior (t+u) (y u)‖ ≤ e := by
    unfold vel
    rw [hCached]
    exact hAcc.2
  obtain ⟨hCenter,hError,hpar,hSmall⟩ := paper_ready_margins_of_good_tape hh hη hη1 hL
    hL₁ hDim hLD hA hf hch hstep hdim hRadius hTilt
  have hTestCache := (MaskedPredictorData.tests_of_notMem_badRun data prior _ _ _ q hTest).1
  have hExact (u : ℝ) (hu : u ∈ Icc 0 h) :
      Integrable (fun a => Real.exp (U*channelComplexTiltStatistic prior (t+u) (y u) a))
        (Channel.posterior prior (t+u) (y u)) ∧
      (∫ a,Real.exp (U*channelComplexTiltStatistic prior (t+u) (y u) a)
        ∂Channel.posterior prior (t+u) (y u)) ≤ Real.exp Ktube ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (t+u) (y u))) ≤ F ∧
      ‖Channel.posteriorMean prior (t+u) (y u)-Real.exp u • x.cache l‖ ≤ e/256+A := by
    obtain ⟨hInt,hExp,hCov⟩ := exactElapsed_posterior_tube_of_p2 prior hDprior hmom hh z
      hp2 hsource hcStart hK hA₀ htime htube u hu
    have hAnchor : ‖Real.exp u • (x.cache l-Channel.posteriorMean prior t z)‖ ≤ e/256 := by
      rw [hCached,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact ((mul_le_mul (Real.exp_le_exp.mpr hu.2) hTestCache (norm_nonneg _)
        (Real.exp_nonneg _)).trans hcache).trans (by linarith [Real.sqrt_nonneg (c.eta*L)])
    have hCen := norm_exactCenteredVelocity_le_of_p2 prior hDprior hmom hh z hp2 hu
    have hv : v u = Channel.posteriorMean prior (t+u) (y u) := rfl
    have h₀ := norm_anchor_sub_exact_mean_le u (x.cache l) (Channel.posteriorMean prior t z)
      (v u) hAnchor hCen
    rw [hv,norm_sub_rev] at h₀
    exact ⟨hInt,hExp,hCov,h₀⟩
  have hTube := weighted_native_clipping_tube_of_exact_flow prior t hη.le hη1
    (show 0 < U by exact hU) hKtube hR₀ hKR hF hsmall hquad hTail (le_refl Kreg)
    (show 3*F ≤ (3*f)*L by unfold F; nlinarith)
    (show e/256+A+3*F*(h*e) ≤ R by
      have H := hCenter.trans (min_le_left _ _); unfold A F; linarith only [H])
    (show e/256+A+3*F*(h*e) ≤ (3*f+a+1/256)*Real.sqrt L by
      have H := hCenter.trans (min_le_right _ _); unfold A F; linarith only [H])
    hError (by positivity : 0 ≤ h*e) (Real.sqrt_nonneg (c.eta*L))
    (x.cache l) y point vel hExact hPos hVel
  obtain ⟨hpoint,hvel⟩ := c.coherentGuide_paths_are_actual_finite hm hr prior score _ _ _ s j l hgood
  have hx : x.s l = t := rfl
  have hTape := x.exact_overflow_of_weighted_native_tube l prior
    (memLp_prior_of_nn_moment prior hmom) score hη hη1 hh hone
    (c.readyAt_clock_zero (d:=d) hm hr (s,j)) (c.readyAt_clock_strict (d:=d) hab hN hm hr (s,j))
    (Nat.mul_pos (Nat.succ_pos _) hm) (c.readyAt_clock_end (d:=d) hm hr (s,j)).ge
    (show 2 ≤ p by unfold p; linarith only [hL₁]) (show 0 < U/6 by positivity) hreg hR hL
    (show 0 ≤ 3*f by linarith) (show 0 ≤ 3*f+a+1/256 by linarith)
    hClip0 hpar hCut hSmall hClip (by
      rw [hx,hpoint,hvel]
      exact hTube)
  refine ⟨hTape.1,hTape.2.trans_eq ?_⟩
  change (1/c.eta)*h*((c.Cclip*e)^2*(16:ℝ)^(-p)) = _
  have hhp : 0 < h := hh
  have he2 : e^2 = c.eta*(4*c.sigma/h) := Real.sq_sqrt (mul_nonneg hη.le
    (zero_le_one.trans hL))
  have hrad : (1/c.eta)*h*(c.Cclip*e)^2 = 4*c.Cclip^2*c.sigma := by
    rw [mul_pow,he2]
    field_simp [hη.ne',hhp.ne']
  rw [← mul_assoc,hrad]

end SqrtDiffusion.Algorithm.Digestion
