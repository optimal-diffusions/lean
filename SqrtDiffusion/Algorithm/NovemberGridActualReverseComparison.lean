import SqrtDiffusion.Algorithm.NovemberGridExactWeakClock
import SqrtDiffusion.Corrector.NovemberLearnedClippedComparison

/-! The physical conditional comparison for the exact November grid row.
The exact comparator, its weak realization, endpoint and MSE clock are all supplied
by the actual conditional reverse kernel. The independent implementation-TV and
Gaussian-guide overflow inputs remain explicitly visible. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Corrector.November
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

theorem exactGuide_cancel (prior : Measure V) [IsProbabilityMeasure prior] (s η : ℝ) (force : ℝ → V) :
    driftPlus (fun u y => force u-η • y)
      (scoreResidual η force (fun u y => Channel.posteriorMean prior (s+u) y)) =
    fun u y => reverseDrift prior η (s+u) y := by
  funext u y
  have cancel (p q r : V) : (p-q)+(r-p)=r-q := by abel
  exact cancel _ _ _

theorem localExactDrift_locallyBounded (prior : Measure V) [IsProbabilityMeasure prior]
    {C : ℝ} (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C) (s η h : ℝ) :
    IsLocallyBoundedDrift h (fun u y => reverseDrift prior η (s+u) y) := by
  let f := fun p : Icc 0 h × V => reverseDrift prior η (s+p.1) p.2
  have hf : Continuous f := (continuous_reverseDrift_joint prior (memLp_prior_of_nn_moment prior hm) η).comp
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  intro p; refine ⟨{q | ‖f q‖ < ‖f p‖+1}, isOpen_lt hf.norm continuous_const,?_,‖f p‖+1,by positivity,?_⟩
  · exact lt_add_one (‖f p‖)
  · intro q hq; exact le_of_lt hq

theorem localExactState_endpoint (prior : Measure V) [IsProbabilityMeasure prior]
    {C η s h : ℝ} (hC : 0 ≤ C) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (hη : 0 ≤ η) (hh : 0 ≤ h) (z : V) :
    ((localExactBase (ι := ι) s h hh).map (localExactState prior hC hm hη hh z)).map
      (fun w => w ⟨h,hh,le_rfl⟩) = reverseTransitionKernel (a := s) (b := s+h) prior hC hm hη (le_add_of_nonneg_right hh) z := by
  rw [localExactState_law]
  have H := localExactScoreLaw_eval (s := s) prior hC hm hη hh (b := s+h) le_rfl
    (u := h) (show h ∈ Icc 0 h from ⟨hh,le_rfl⟩) z
  have he : (fun w : VectorPath 0 h ι => forcingExtension hh w h) = (fun w => w ⟨h,hh,le_rfl⟩) :=
    funext fun w => forcingExtension_of_mem hh w ⟨hh,le_rfl⟩
  simpa only [he,panelTrAll_eq (b := s+h) prior hC hm hη (show s ≤ s+h from le_add_of_nonneg_right hh) le_rfl] using H

private theorem rowHellinger_congr_left {V' : Type*} [MeasurableSpace V'] {P Q K : Measure V'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure K] (h : P=Q) :
    squaredHellinger P K = squaredHellinger Q K := by subst Q; rfl

set_option maxHeartbeats 750000 in
/-- The local H² estimate uses the true analytic endpoint on its LHS and the same
conditional score row as the global budget on its RHS. No `hP`, marginal matching,
exact drift local-bound, or path-to-score estimate is asked of the caller. -/
theorem actualReverseRow_physicalHellinger {ΩG ΩQ : Type*} [MeasurableSpace ΩG] [MeasurableSpace ΩQ]
    (prior : Measure V) [IsProbabilityMeasure prior] {C η s h b R M ε : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (hη : 0 < η) (hh : 0 ≤ h) (hb : s+h ≤ b) (hR : 0 ≤ R) (z : V)
    (force : ℝ → V) (hF : Measurable (fun t : Icc 0 h => force t))
    (hGuideLocal : IsLocallyBoundedDrift h (fun u y => force u-η • y))
    (mLearn : ℝ → V → V) (hLearn : Measurable (Function.uncurry mLearn))
    {FG : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩG)} {μG : Measure ΩG}
    {BG ZG : ΩG → VectorPath 0 h ι}
    {FQ : Filtration (Icc 0 h) (inferInstance : MeasurableSpace ΩQ)} {μQ : Measure ΩQ}
    {BQ ZQ : ΩQ → VectorPath 0 h ι}
    (hG : IsWeakAdditiveSolution hh η z (fun u y => force u-η • y) FG μG BG ZG)
    (hQ : IsWeakAdditiveSolution hh η z (driftPlus (fun u y => force u-η • y)
      (clipField R (scoreResidual η force (fun u y => mLearn (s+u) y)))) FQ μQ BQ ZQ)
    (hM : 0 ≤ M) (hscore : rowScore (panelTrAll prior hC hm hη.le b) (posteriorScoreError prior mLearn)
      s (s+h) z ≤ ENNReal.ofReal M)
    (hpos : 0 < ε/1000) (hsmall : ε/1000 < 1)
    (hcap : h*R^2/(2*η) ≤ boundedLossEnergyThreshold (ε/1000))
    (hInt : Integrable (exactClippingOverflow η R (fun u y => force u-η • y)
      (scoreResidual η force (fun u y => Channel.posteriorMean prior (s+u) y))) (μG.map ZG))
    (K : Measure V) [IsProbabilityMeasure K]
    (hTV : let _ : IsProbabilityMeasure μQ := hQ.brownian.probability
      totalVariationDistance ((μQ.map ZQ).map (fun w => w ⟨h,hh,le_rfl⟩)) K ≤ ε) :
    squaredHellinger (reverseTransitionKernel (a := s) (b := s+h) prior hC hm hη.le (le_add_of_nonneg_right hh) z) K ≤
    90*Real.exp 1*(∫ w, exactClippingOverflow η R (fun u y => force u-η • y)
      (scoreResidual η force (fun u y => Channel.posteriorMean prior (s+u) y)) w ∂μG.map ZG) +
      4*((1+η)^2*M/η) + 4*ε := by
  let drift := fun (u : ℝ) (y : V) => force u - η • y
  let post := fun u y => Channel.posteriorMean prior (s+u) y
  let tr := fun p : Icc 0 h × V => (s+p.1.val,p.2)
  have htr : Measurable tr := (measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
  have hd : Measurable (fun p : Icc 0 h × V => drift p.1 p.2) :=
    (hF.comp measurable_fst).sub (measurable_snd.const_smul η)
  have hp := localExactState_isWeak (s := s) prior hC hm hη.le hh z
  have hl := localExactDrift_locallyBounded prior hm s η h
  rw [← exactGuide_cancel prior s η force] at hp hl
  have hScore := (localExactScoreLaw_mse_eq_rowScore (s := s) prior hC hm hη.le hh hb z
    (measurable_posteriorScoreError prior hLearn)).le.trans hscore
  rw [← localExactState_law (s := s) prior hC hm hη.le hh z] at hScore
  have H := learnedClipped_implementedEndpoint_of_overflow (hh := hh) hη hR drift force post
    (fun u y => mLearn (s+u) y) hd hF ((Channel.measurable_posteriorMean prior).comp htr)
    (hLearn.comp htr) hGuideLocal hl hG hp hQ hM hScore hpos hsmall hcap hInt
    (fun w => w ⟨h,hh,le_rfl⟩) (ContinuousMap.measurable_eval _) K hTV
  dsimp only at H
  exact (rowHellinger_congr_left (K := K) (localExactState_endpoint (s := s) prior hC hm hη.le hh z).symm).le.trans H

end SqrtDiffusion.NovemberGridPadding.SinglePath
