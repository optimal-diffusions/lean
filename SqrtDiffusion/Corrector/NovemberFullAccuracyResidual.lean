import SqrtDiffusion.Corrector.NovemberWeightedResidualMoment
import SqrtDiffusion.Predictor.NovemberCausalExactFlowMoment
import SqrtDiffusion.Predictor.NovemberCausalPosteriorMargins

/-! Transfer actual full-path accuracy to the physical residual section.
No weak endpoint or score magnitude is assumed here. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1800000 in
theorem computedResidual_section_moment_of_full_accuracy
    (prior : Measure E) [IsProbabilityMeasure prior]
    (s η pMom Rrow : ℝ) (z cache : E) (Y Vpay : ℝ → E)
    {PriorD h γ τ A Frob cStart K FStart W Ktube R₀ rX rV cacheErr : ℝ}
    (hD : 0 ≤ PriorD) (hMoment : (∫⁻ u, ENNReal.ofReal (‖u‖^2) ∂prior) ≤ ENNReal.ofReal PriorD)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hη : 0 < η) (hη₁ : η < 1)
    (hp : 2 ≤ pMom) (hA : 0 ≤ A) (hcStart : 0 < cStart) (hK : 0 ≤ K)
    (hKtube : 1 ≤ Ktube) (hR₀ : 0 ≤ R₀) (hKR : Ktube ≤ R₀^2) (hF : 1 ≤ Frob)
    (hTime : h ≤ forwardMomentsTauStar cStart)
    (hTube : forwardMomentsConst cStart*(K+(h*A)^2) ≤ Ktube)
    (hSmall : rX*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp cStart)))
    (hQuad : rX^2/(forwardMomentsExp cStart) ≤ 1)
    (hTail : Ktube+1+Real.log (4/(forwardMomentsExp cStart)) ≤ (forwardMomentsExp cStart)*R₀^2/2)
    (hSource : PicardStartingCaps prior s z cStart K FStart W)
    (hp2 : ExactFlowP2 prior (s := s) hD hMoment hh z γ τ A Frob)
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
    (hRow : Cclip*Real.sqrt (η*L) ≤ Rrow)
    (hCache : Real.exp h*‖cache - Channel.posteriorMean prior s z‖ ≤ cacheErr)
    (hGood : let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
      (∀ t ∈ Icc 0 h, ‖Y t-exactElapsed prior hD hMoment sh z t‖ ≤ rX) ∧
      (∀ t ∈ Ioc 0 h, ‖Vpay t-exactElapsedVelocity prior hD hMoment sh z t‖ ≤ rV)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 h),
      let v := lag η t
      MemLp (referenceResidual prior s η t (Y v) cache (Vpay v))
        (ENNReal.ofReal pMom) (stdGaussian E) ∧
      lpNorm (referenceResidual prior s η t (Y v) cache (Vpay v))
        (ENNReal.ofReal pMom) (stdGaussian E) ≤ Rrow/16 := by
  let sh : s ≤ s+h := le_add_of_nonneg_right hh.le
  let cref := Channel.posteriorMean prior s z
  let Yref := exactElapsed prior hD hMoment sh z
  let Vref := exactElapsedVelocity prior hD hMoment sh z
  let c₀ := forwardMomentsExp cStart
  have hc₀ : 0 < c₀ := forwardMomentsExp_pos hcStart
  have hK₁ : 1 ≤ Kreg := by
    refine le_trans ?_ hReg
    nlinarith only [mul_nonneg hc₀.le (zero_le_one.trans hKtube), hKtube]
  have htube := exactElapsed_posterior_tube_of_p2 prior hD hMoment hh z hp2 hSource hcStart hK hA hTime hTube
  have H := computedResidual_section_moment_weighted prior s η h pMom (c₀/6) Kreg R L Ac Bc Dc Cclip
    hη hη₁.le hh₁ hp (by positivity) hK₁ hR hL hAc hBc hpar hcut hsmallC hClip Y Vpay cache
  refine (H ?_).mono ?_
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc,
      ae_restrict_of_ae (s := Icc 0 h) (Measure.ae_ne (volume : Measure ℝ) 0)] with t ht ht0
    have htpos := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let v := lag η t
    have hvpos : 0 < v := mul_pos (sub_pos.mpr hη₁) htpos
    have hvle : v ≤ h :=
      (show (1-η)*t ≤ 1*t from mul_le_mul_of_nonneg_right (by linarith) ht.1).trans (by simpa using ht.2)
    have hv : v ∈ Icc 0 h := ⟨hvpos.le,hvle⟩
    have hdist : ‖Y v-Yref v‖ ≤ rX := hGood.1 v hv
    have hvel : ‖Vpay v-Vref v‖ ≤ rV := hGood.2 v ⟨hvpos,hvle⟩
    obtain ⟨hi,hM,hC⟩ := htube v hv
    obtain ⟨hI,hB,hcov,hx⟩ := posterior_neighborhood_from_exact prior (s+v)
      c₀ Ktube R₀ Frob rX hc₀ hKtube hR₀ hKR hF hSmall hQuad hTail (Yref v) hi hM hC (Y v) hdist
    let μ := Channel.posteriorMean prior (s+v) (Y v)
    have hlip : ‖μ-Vref v‖ ≤ 3*Frob*rX :=
      hx.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hcach : ‖Real.exp v • (cache-cref)‖ ≤ cacheErr := by
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hvle) (norm_nonneg _)).trans hCache
    have ha : ‖Vref v-Real.exp v • cref‖ ≤ A :=
      norm_exactCenteredVelocity_le_of_p2 prior hD hMoment hh z hp2 hv
    have hcent : ‖μ-Real.exp v • cache‖ ≤ 3*Frob*rX+A+cacheErr := by
      have he : μ-Real.exp v • cache =
          (μ-Vref v)+(Vref v-Real.exp v • cref)-Real.exp v • (cache-cref) := by
        rw [smul_sub]
        abel
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hlip ha)) hcach)
    have hdef' : (1-η)*‖μ-Vpay v‖ ≤ Dc*Real.sqrt (η*L) := by
      have he : μ-Vpay v = (μ-Vref v)-(Vpay v-Vref v) := by abel
      have h0 := mul_le_mul_of_nonneg_right (show 1-η ≤ 1 by linarith [hη.le]) (norm_nonneg (μ-Vpay v))
      rw [one_mul] at h0
      refine h0.trans ?_
      rw [he]
      exact (norm_sub_le _ _).trans ((add_le_add hlip hvel).trans hDef)
    have hE := radial_exp_moment_of_source prior (s+v) (c₀/6) ((17+c₀)*Ktube)
      (by positivity) (Y v) hI hB
    refine ⟨htpos,ht.2,?_,hE.1,hE.2.trans (Real.exp_le_exp.mpr hReg),hcov.trans hDiff,
      hcent.trans (hAnchor.trans (min_le_right _ _)),hdef'⟩
    rw [norm_sub_rev]
    exact hcent.trans (hAnchor.trans (min_le_left _ _))
  · intro t ht
    exact ⟨ht.1,ht.2.trans (by linarith only [hRow])⟩

end SqrtDiffusion.Corrector.November
