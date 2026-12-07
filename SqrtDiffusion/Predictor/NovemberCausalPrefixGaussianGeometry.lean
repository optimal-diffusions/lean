import SqrtDiffusion.Predictor.NovemberCausalPhysicalPrefix
import SqrtDiffusion.Predictor.NovemberCausalPosteriorMargins

/-! Convert one deterministic exact-flow posterior tube into the three
pre-draw Gaussian-query inequalities. No random current coordinate occurs
on either side of the implications. -/

open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Oracle
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The exact centered velocity and the cache mismatch control the anchor
at the nominal point. In particular no bound on the uncentered mean occurs. -/
theorem norm_anchor_sub_exact_mean_le (t : ℝ) (cache base mean : E)
    {A C : ℝ} (hC : ‖Real.exp t • (cache-base)‖ ≤ C)
    (hA : ‖mean-Real.exp t • base‖ ≤ A) :
    ‖Real.exp t • cache-mean‖ ≤ C+A := by
  have he : Real.exp t • cache-mean =
      Real.exp t • (cache-base)-(mean-Real.exp t • base) := by rw [smul_sub]; abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hC hA)

set_option maxHeartbeats 1200000 in
/-- The exact posterior radial moment and Frobenius bound control the
next actual query on a tube of radius d. This is the deterministic
pointwise calculation underlying the three a.e. conditions of
`learnedTapeBad_measure_le_actual_MSE`. -/
theorem query_geometry_of_exact_posterior_tube
    (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c K R₀ F d anchorRadius Lq cq T R Kloc B : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hK : 1 ≤ K) (hR₀ : 0 ≤ R₀)
    (hKR : K ≤ R₀^2) (hF : 1 ≤ F)
    (hsmall : d*R₀ ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hquad : d^2/c ≤ 1) (htail : K+1+Real.log (4/c) ≤ c*R₀^2/2)
    (hShift : 2*(d^2/a)+2*a*anchorRadius^2 ≤ cq/Lq) (hTrace : a*(K/c) ≤ T)
    (hAnchor : anchorRadius+3*F*d ≤ R) (hKloc : (17+c)*K ≤ Kloc)
    (hLoc : 32*(1+1/(c/6))*Real.sqrt (a*p)*
      (3*F+Real.exp (-(c/6)*R^2/8)) ≤ B)
    (y x anchor : E) (hx : ‖x-y‖ ≤ d)
    (hA : ‖anchor-Channel.posteriorMean prior u y‖ ≤ anchorRadius)
    (hMom : Integrable (fun w => Real.exp (c*channelComplexTiltStatistic prior u y w))
      (Channel.posterior prior u y))
    (hExp : (∫ w, Real.exp (c*channelComplexTiltStatistic prior u y w)
      ∂Channel.posterior prior u y) ≤ Real.exp K)
    (hCov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u y)) ≤ F) :
    ‖queryComparisonShift a (x-y) anchor (Channel.posteriorMean prior u y)‖^2 ≤ cq/Lq ∧
      a*Matrix.trace (channelCovarianceMatrix prior u y) ≤ T ∧
      ‖anchor-Channel.posteriorMean prior u x‖ ≤ R ∧
      Integrable (fun w => Real.exp ((c/6)*‖Channel.posteriorFluctuation prior u x w‖^2))
        (Channel.posterior prior u x) ∧
      (∫ w, Real.exp ((c/6)*‖Channel.posteriorFluctuation prior u x w‖^2)
        ∂Channel.posterior prior u x) ≤ Real.exp Kloc ∧
      likelihoodErrorScale prior u a p (c/6) R x ≤ B := by
  have hδ := query_shift_from_separate_margins a ha (x-y) anchor (Channel.posteriorMean prior u y)
  have hd₂ := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hA₂ := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hShift' : ‖queryComparisonShift a (x-y) anchor (Channel.posteriorMean prior u y)‖^2 ≤ cq/Lq := by
    refine hδ.trans ((add_le_add ?_ ?_).trans hShift)
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd₂ ha.le) (by norm_num)
    · exact mul_le_mul_of_nonneg_left hA₂ (by positivity)
  obtain ⟨hintRad, hRad⟩ := radial_exp_moment_of_source prior u c K hc.le y hMom hExp
  have hTrace' := (mul_le_mul_of_nonneg_left
    (posteriorTrace_le_of_radial_exp prior u c K hc y hintRad hRad) ha.le).trans hTrace
  obtain ⟨hi,hExpX,hCovX,hMean⟩ := posterior_neighborhood_from_exact prior u c K R₀ F d hc hK hR₀
    hKR hF hsmall hquad htail y hMom hExp hCov x hx
  obtain ⟨hRadX,hMomentX⟩ := radial_exp_moment_of_source prior u (c/6) ((17+c)*K)
    (by positivity) x hi hExpX
  have hw : ‖Channel.posteriorMean prior u x-Channel.posteriorMean prior u y‖ ≤ 3*F*d :=
    hMean.trans (mul_le_mul_of_nonneg_left hx (by linarith only [hF]))
  have hanchorX : ‖anchor-Channel.posteriorMean prior u x‖ ≤ R := by
    have hdif : anchor-Channel.posteriorMean prior u x =
        (anchor-Channel.posteriorMean prior u y) -
          (Channel.posteriorMean prior u x-Channel.posteriorMean prior u y) := by abel
    rw [hdif]
    exact (norm_sub_le _ _).trans ((add_le_add hA hw).trans hAnchor)
  have hlocX : likelihoodErrorScale prior u a p (c/6) R x ≤ B := by
    unfold likelihoodErrorScale
    have hFactor : 0 ≤ 32*(1+1/(c/6))*Real.sqrt (a*p) := by positivity
    exact (mul_le_mul_of_nonneg_left (add_le_add hCovX le_rfl) hFactor).trans hLoc
  exact ⟨hShift',hTrace',hanchorX,hRadX,hMomentX.trans (Real.exp_le_exp.mpr hKloc),hlocX⟩

end SqrtDiffusion.Predictor.NovemberCausal
