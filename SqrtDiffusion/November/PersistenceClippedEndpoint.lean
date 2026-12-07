import SqrtDiffusion.November.PersistenceContinuousControl

open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι

theorem continuous_windowClip {R : ℝ} (hR : 0≤R) : Continuous (windowClip R : E → E) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    change Tendsto _ (𝓝 0) (𝓝 (windowClip R (0:E)))
    rw [show windowClip R (0:E)=0 by simp [windowClip]]
    apply squeeze_zero_norm (fun x : E => (windowClip_norm hR x).trans_le (min_le_right _ _))
    simpa using (continuous_norm.continuousAt (x:=(0:E))).tendsto
  · exact (continuousAt_const.min (continuousAt_const.div continuousAt_id.norm (norm_ne_zero_iff.mpr hx))).smul continuousAt_id

theorem continuous_persistenceForce (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η : ℝ) (hH : 0≤H) (z : E) :
    Continuous (persistenceForce π₀ hD hm s H η hH z) := by
  let c := startFlow π₀ hD hm s H hH z
  have hc : Continuous c := (forcingExtension (le_add_of_nonneg_right hH)
    (reverseSolutionPath π₀ hD hm (eta:=0) le_rfl (le_add_of_nonneg_right hH) (z,0))).continuous.comp
      (continuous_const.add continuous_id)
  have m := (contDiff_posteriorMean_joint π₀).continuous
  let v := fun t : ℝ => (1-η)*t
  have hv : Continuous v := continuous_const.mul continuous_id
  have post : Continuous (fun t => posteriorMean π₀ (s+v t) (c (v t))) :=
    m.comp ((continuous_const.add hv).prodMk (hc.comp hv))
  change Continuous (fun t => ((1+η)*exp t) • posteriorMean π₀ s z+
    ((1-η)*exp (-(η*t))) • (posteriorMean π₀ (s+v t) (c (v t))-exp (v t) • posteriorMean π₀ s z))
  fun_prop

/-- The continuous Gaussian endpoint comparison for the manuscript's actual
clipped forcing. X is any continuous adapted realization satisfying the
integrating-factor equation at the test time on the guide Brownian clock. -/
theorem persistenceClipped_endpoint_high (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H T η R p threshold : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hπ : MemLp id 2 π₀)
    (hT : 0<T) (hH : T≤H) (he : 0<η) (hR : 0≤R) (hp : 0≤p) (z : E)
    (budget : (1+2*p)*(T*R^2/(2*η))≤1) (μ : Measure U) [IsProbabilityMeasure μ]
    (X : ℝ → U × VectorPath 0 (guideClock η T) ι → E)
    (adapt : ∀ t : Icc 0 T,Measurable[brownianHistoryFiltration (guideClock_nonneg he.le hT.le)
      (windowClockTime he.le t)] (X t))
    (paths : ∀ᵐ w ∂μ.prod (vectorPathLaw (guideClock_nonneg he.le hT.le) ι),Continuous (fun t => X t w)) :
    let nn := hT.le.trans hH
    let zero : Icc 0 T := ⟨0,le_rfl,hT.le⟩
    let last : Icc 0 T := ⟨T,hT.le,le_rfl⟩
    let P := μ.prod (vectorPathLaw (guideClock_nonneg he.le hT.le) ι)
    let base := fun w : U × VectorPath 0 (guideClock η T) ι =>
      w.2 (windowClockTime he.le last)-w.2 (windowClockTime he.le zero)
    let high := {x | threshold<sqrt (covarianceEnergy π₀ (s+T) x)}
    (∀ᵐ w ∂P,X T w=persistenceDecode π₀ hD hm s H η nn z T
      (base w+∫ t in (0:ℝ)..T,exp (η*t) • persistenceClipField π₀ hD hm s H η R nn z t (X t w))) →
    (P.map (X T)) high≤windowExp 1*regularStartAffineEndpoint π₀ hD hm s H nn η T z high+windowExp (-p) := by
  intro nn zero last P base high eq
  let f t (w : U × VectorPath 0 (guideClock η T) ι) := persistenceClipField π₀ hD hm s H η R nn z t (X t w)
  let F := persistenceDecode π₀ hD hm s H η nn z T
  let B := F ⁻¹' high
  have cF : Continuous F := by unfold F persistenceDecode;fun_prop
  have op : IsOpen high := isOpen_persistence_high π₀ hπ (s+T) threshold
  have oB : IsOpen B := op.preimage cF
  have joint := (contDiff_posteriorMean_joint π₀).continuous
  have mf (t : Icc 0 T) : Measurable[brownianHistoryFiltration (guideClock_nonneg he.le hT.le)
      (windowClockTime he.le t)] (f t) := by
    have field : Continuous (persistenceClipField π₀ hD hm s H η R nn z t) :=
      (continuous_windowClip hR).comp (((joint.comp (continuous_const.prodMk continuous_id)).const_smul (1+η)).sub continuous_const)
    exact field.measurable.comp (adapt t)
  have cap t (_ : t∈Icc 0 T) w : ‖f t w‖≤R := (windowClip_norm hR _).trans_le (min_le_left _ _)
  have cf : ∀ᵐ w ∂P,Continuous (fun t => f t w) := by
    filter_upwards [paths] with w hw
    exact (continuous_windowClip hR).comp (((joint.comp ((continuous_const.add continuous_id).prodMk hw)).const_smul (1+η)).sub
      (continuous_persistenceForce π₀ hD hm s H η nn z))
  have bd := window_clock_integral_open he hT hp μ f mf cap cf budget B oB
  let φ := high.indicator (fun _ => (1:ℝ≥0∞))
  have ox : Measurable (X T) := (adapt last).mono ((brownianHistoryFiltration _).le _) le_rfl
  have mφ : Measurable φ := measurable_const.indicator op.measurableSet
  have decode y : B.indicator (fun _ => (1:ℝ≥0∞)) y=φ (F y) := by
    classical
    by_cases hy : F y∈high
    · simp [B,φ,hy]
    · simp [B,φ,hy]
  have g n : F (sqrt (guideClock η T) • n)=(exp (η*T))⁻¹ •
      (startFlow π₀ hD hm s H nn z ((1-η)*T)+((exp (η*T))^2-1) • (exp ((1-η)*T) • posteriorMean π₀ s z)+sqrt ((exp (η*T))^2-1) • n) := by
    simp [F,persistenceDecode,guideClock,two_mul,exp_add,pow_two]
  dsimp only at bd
  simp_rw [decode] at bd
  have left : (∫⁻ w,φ (X T w) ∂P)=∫⁻ w,φ (F (base w+∫ t in (0:ℝ)..T,exp (η*t) • f t w)) ∂P :=
    lintegral_congr_ae (eq.mono fun w h => congrArg φ h)
  have gref : (∫⁻ x,φ x ∂regularStartAffineEndpoint π₀ hD hm s H nn η T z)=∫⁻ n,φ (F (sqrt (guideClock η T) • n)) ∂stdGaussian E := by
    rw [regularStartAffineEndpoint,lintegral_map mφ (by fun_prop)]
    simp_rw [g]
  have changeP := lintegral_map (μ:=P) mφ ox
  rw [←gref] at bd
  have claim := (changeP.trans left).le.trans bd
  simpa only [φ,lintegral_indicator op.measurableSet,lintegral_const,one_mul,Measure.restrict_apply_univ] using claim

end SqrtDiffusion.November
