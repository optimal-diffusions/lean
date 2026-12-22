import SqrtDiffusion.CurrentUpper.DriftRegularPoint
import SqrtDiffusion.CurrentUpper.SourceACGuide

/-! Literal general-form drift comparison for an arbitrary AC curve. The
reference weak solution and its Gaussian law are constructed, and eta=1 is
handled by its vanishing defect coefficient before taking any time pullback. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

set_option maxHeartbeats 1600000 in
theorem source_general_drift (S : SourceDriftCalibration) {d : ℕ} (hd : 1≤d)
    {ds ε δ eta : ℝ} (hds : 1≤ds) (hε : 0<ε) (hε1 : ε≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (heta : 0<eta) (heta1 : eta≤1)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0≤Dprior)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (z cache : EuclideanSpace ℝ (Fin d))
    (curve : ℝ → EuclideanSpace ℝ (Fin d)) (hAC : AbsolutelyContinuousOnInterval curve 0 h)
    (hzero : curve 0=z) :
    let p:=sourceProblemParameters S.source ds ε δ eta
    let c:=p.config d
    let lev:=4*c.sigma/h
    let eps:=Real.sqrt (eta*lev)
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (Real.sqrt c.D) (eta*c.D) →
    RegularPoint prior (s:=s) hDprior hm hh (p.ell d) c.D lev
      (sourceRegularityCoefficient S.source.source.source.tuning.analytic.amp) z →
    (∀ u∈Icc (0:ℝ) h,‖curve u-exactElapsed prior hDprior hm
      (le_add_of_nonneg_right (a:=s) hh.le) z u‖≤h*eps) →
    (∀ u∈Icc (0:ℝ) h,‖Channel.posteriorMean prior (s+u) (curve u)-Real.exp u • cache‖≤3*Real.sqrt lev) →
    (∀ᵐ u : ℝ,u∈Icc (0:ℝ) h →
      ‖intervalACDerivative h curve u-Channel.posteriorMean prior (s+u) (curve u)‖≤eps) →
    ∃ v : ℝ → EuclideanSpace ℝ (Fin d),∃ hi : Integrable v volume,
      Measurable v ∧ v=ᵐ[volume] intervalACDerivative h curve ∧
      IsWeakAdditiveSolution hh.le eta z (fun t y => boundedGuideForce eta cache v t-eta • y)
        (brownianHistoryFiltration hh.le) ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d)))
        Prod.snd (affineReference hh.le heta.le (boundedGuidePath h eta z cache v hi)) ∧
      (∀ t : Icc (0:ℝ) h,
        ((Measure.dirac ()).prod (vectorPathLaw hh.le (Fin d))).map
          (fun w => affineReference hh.le heta.le (boundedGuidePath h eta z cache v hi) w t)=
          (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g => SqrtDiffusion.Oracle.estimateQuery
            (referenceTilt eta t.val) (curve (lag eta t.val)) (Real.exp (lag eta t.val) • cache) g)) ∧
      ∀ᵐ tau : ℝ,tau∈Ioc (0:ℝ) h →
        MemLp (referenceResidual prior s eta tau (curve (lag eta tau)) cache (v (lag eta tau)))
          (ENNReal.ofReal (p.ell d)) (stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
          lpNorm (referenceResidual prior s eta tau (curve (lag eta tau)) cache (v (lag eta tau)))
            (ENNReal.ofReal (p.ell d)) (stdGaussian (EuclideanSpace ℝ (Fin d)))≤(256:ℝ)*eps/16 := by
  intro p c lev eps hlo hhi hz hpos hmean hdefect
  let mean:=fun u => Channel.posteriorMean prior (s+u) (curve u)
  have heps : 0≤eps:=Real.sqrt_nonneg _
  obtain ⟨v,hvi,hvm,_,hve,hweak,hquery⟩:=exists_ac_guide_reference hh.le heta.le heta1
    heps (by positivity : 0≤3*Real.sqrt lev) curve mean cache hAC hmean hdefect
  refine ⟨v,hvi,hvm,hve,?_,?_,?_⟩
  · simpa only [hzero] using hweak
  · simpa only [hzero] using hquery
  have hlag (tau : ℝ) (ht : tau∈Icc (0:ℝ) h) : lag eta tau∈Icc (0:ℝ) h := by
    unfold lag
    constructor
    · exact mul_nonneg (sub_nonneg.mpr heta1) ht.1
    · have H:=mul_le_mul_of_nonneg_right (by linarith only [heta] : 1-eta≤1) ht.1
      nlinarith only [H,ht.2]
  have hweighted : ∀ᵐ tau : ℝ,tau∈Icc (0:ℝ) h →
      (1-eta)*‖mean (lag eta tau)-v (lag eta tau)‖≤eps := by
    by_cases he : eta=1
    · filter_upwards [] with tau _
      simpa only [he,sub_self,zero_mul] using heps
    · have H : ∀ᵐ u : ℝ,u∈Icc (0:ℝ) h → ‖mean u-v u‖≤eps := by
        filter_upwards [hve,hdefect] with u hu hv huI
        rw [hu,norm_sub_rev]
        exact hv huI
      filter_upwards [ae_under_nonconstant_lag he H] with tau ht htI
      have H:=mul_le_mul_of_nonneg_left (ht (hlag tau htI)) (sub_nonneg.mpr heta1)
      have H':=mul_le_mul_of_nonneg_right (by linarith only [heta] : 1-eta≤1) heps
      exact H.trans (by simpa only [one_mul] using H')
  filter_upwards [hweighted] with tau ht htI
  have htcc : tau∈Icc (0:ℝ) h:=⟨htI.1.le,htI.2⟩
  have hlt:=hlag tau htcc
  have H:=source_regular_residual S hd hds hε hε1 hδ hδ1 heta heta1 prior hDprior hm hh z
    hlo hhi hz htI.1 htI.2 (curve (lag eta tau)) cache (v (lag eta tau))
    (hpos _ hlt) (hmean _ hlt) (ht htcc)
  simpa only [show (256:ℝ)*eps/16=16*eps by ring] using H

end SqrtDiffusion.CurrentUpper
