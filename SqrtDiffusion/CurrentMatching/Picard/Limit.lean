import SqrtDiffusion.CurrentMatching.Picard.LimitMargins
import SqrtDiffusion.CurrentMatching.Picard.Transport
import SqrtDiffusion.Predictor.NovemberPaperExactFlowP2
import SqrtDiffusion.Predictor.NovemberCausalExactFlowRegularity

/-! Literal finite retention supplies the infinite Picard limit, all later
kappa-1 tests and the named exact flow, without changing p or its time taper. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior Real Filter
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

structure RetainedLimit (P : Parameters) (s : ℝ) (z : EuclideanSpace ℝ ι) where
  curve : ℂ → EuclideanSpace ℂ ι
  convergence : TendstoUniformlyOn (centeredPicardIterate prior s z) curve atTop P.domain
  zero : curve 0=0
  complex_ode : ∀ t∈interior P.domain, HasDerivAt curve (centeredVelocity prior s z (t,curve t)) t
  real_ode : ∀ r∈Icc (0:ℝ) P.h, HasDerivAt (fun v : ℝ => picardRealPart (curve (v:ℂ)))
    (realCenteredPicardVelocity prior s z r (picardRealPart (curve (r:ℂ)))) r
  cauchy : ∀ r∈Icc (0:ℝ) P.h, ∀ n : ℕ,
    ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,curve t)) (r:ℂ)‖≤
      n.factorial*(P.A/4)/(P.γ*(r+P.τ))^n
  slices : ∀ n t, t∈P.domain → centeredPicardIterate prior s z n t∈
    centeredPicardSlice prior s z t P.p (P.κ-1) (P.Hmax*sqrt (512*P.D))

set_option maxHeartbeats 1600000 in
theorem retained_limit (P : Parameters) (s : ℝ)
    (hL : P.p*P.h*P.L≤transportReserve) (hD : P.p*P.h*sqrt P.D≤transportReserve)
    {ell : ℝ} (hell : 1≤ell) (hlog : log (2+P.D)≤2*ell)
    {z : EuclideanSpace ℝ ι} (hz : z∈retainedSet prior P s (Nat.ceil (16*ell)+1)) :
    Nonempty (RetainedLimit prior P s z) := by
  have hDim : 0<512*P.D:=by linarith [P.dimension]
  have hκ : 0≤P.κ:=by linarith [P.confidence]
  have hMom:=limit_moment_margins P
  have hTail:=limit_tail_margins P hL hD hell hlog
  have hInit : ∀ y∈initialSet prior s P.D 128 P.L,
      PicardStartingCaps prior s y (1/32) (512*P.D) (128*P.L) (2560*P.D) :=
    fun _y hy => initialSet_caps prior s P.dimension hy
  have hAr : P.A/4≤sqrt (512*P.D) := by linarith [P.A_le_radius,P.A_nonneg]
  obtain ⟨U,hConv,hZero,hDer,hReal,hCauchy⟩:=centeredPicard_solution_of_retainedStart prior
    (initialSet prior s P.D 128 P.L) s z P.step_pos.le P.taper_pos P.origin_pos
    P.exponent hκ (by norm_num : (0:ℝ)<1/32) hDim hInit hMom.1 (Nat.ceil (16*ell)) hz
    P.short hMom.2.1 hMom.2.2.1 hMom.2.2.2 hTail.1 hAr hTail.2
  have hAll:=centeredPicardIterates_mem_slices_of_retainedStart prior
    (initialSet prior s P.D 128 P.L) s z P.step_pos.le P.taper_pos P.origin_pos
    P.exponent hκ (by norm_num : (0:ℝ)<1/32) hDim
    (hInit z (retainedSet_previous prior P s _ hz).1) hMom.1 (Nat.ceil (16*ell)) hz
    P.short hMom.2.1 hMom.2.2.1 hMom.2.2.2 hTail.1 hAr hTail.2
  exact ⟨⟨U,hConv,hZero,hDer,hReal,hCauchy,hAll⟩⟩

/-- The actual potential is at most kappa-1 for every subsequent iterate. -/
theorem RetainedLimit.potential (P : Parameters) (s : ℝ) (z : EuclideanSpace ℝ ι)
    (H : RetainedLimit prior P s z) (n : ℕ) {t : ℂ} (ht : t∈P.domain) :
    centeredPotential prior s z (t,centeredPicardIterate prior s z n t) P.p≤P.κ-1 :=
  ((centeredPicardSlice_iff_potential prior s z t P.p (P.κ-1) _
    (by linarith [P.exponent]) _ (H.slices n t ht).2.1).1 (H.slices n t ht)).2

/-- The named physical flow has the same Cauchy and covariance bounds at
this literal retained start; the finite retained set is not enlarged. -/
theorem RetainedLimit.exactFlowP2 (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (H : RetainedLimit prior P s z)
    {Dprior : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior) :
    ExactFlowP2 prior (s:=s) hDprior hm P.step_pos z P.γ P.τ (P.A/4) (complexVelocityConstant*P.L) := by
  have hMom:=limit_moment_margins P
  have hκ : 0≤P.κ:=by linarith [P.confidence]
  have hCaps:=initialSet_caps prior s P.dimension hz
  have hC:=exactCenteredDisplacement_cauchy_of_centeredPicardLimit prior hDprior hm P.step_pos z
    P.taper_pos P.origin_pos H.zero H.complex_ode H.real_ode H.cauchy
  refine ⟨hC.1,hC.2,?_⟩
  have hCov:=posteriorCovarianceFrobenius_exactFlow_le_of_picardLimit prior hDprior hm z
    P.step_pos.le P.taper_pos P.origin_pos P.exponent hκ P.short hCaps.frob hCaps.fourth
    hMom.1 H.convergence H.zero H.real_ode
    (fun t ht => Eventually.of_forall fun n => centeredPicardSlice_mono prior s z t P.p _
      (by linarith : P.κ-1≤P.κ) (H.slices n t ht))
  intro r hr
  exact (hCov r hr).trans hMom.2.2.2

theorem RetainedLimit.smooth (P : Parameters) (s : ℝ) (z : EuclideanSpace ℝ ι)
    (H : RetainedLimit prior P s z) {Dprior : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior) (n : ℕ) :
    ContDiffOn ℝ n (exactCenteredDisplacement prior (s:=s) hDprior hm P.step_pos.le z) (Icc 0 P.h) :=
  contDiffOn_exactCenteredDisplacement_of_complex prior hDprior hm P.step_pos z
    P.taper_pos P.origin_pos H.zero H.complex_ode H.real_ode n

end SqrtDiffusion.CurrentMatching.Picard
