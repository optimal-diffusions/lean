import DiffusionLower.CurrentManuscript.InformationFlow

/-! The genuine Gaussian mutual information has derivative equal to averaged posterior trace. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 700000

theorem channel_information_increment_of_moment_bound (μ : Measure E) [IsProbabilityMeasure μ]
    {D a H : ℝ} (hD : 0≤D) (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hH : 0≤H) :
    (channelMutualInformation μ (a+H)).toReal-(channelMutualInformation μ a).toReal=
      ∫u in a..a+H,averagedCovarianceTrace μ u := by
  have hμ := SqrtDiffusion.Diffusion.memLp_prior_of_nn_moment μ hm
  let Z := startFlow μ hD hm a H hH
  let P := outputLaw μ a
  let T := volume.restrict (Ioc 0 H)
  let F : ℝ × E → ℝ := fun p => operatorTrace (posteriorCovariance μ (a+p.1) (Z p.2 p.1))
  obtain ⟨hInt,hAverage⟩ := information_flow_trace_average μ (a:=a) hD hm hH
  have hPath : Integrable (fun z => ∫t in 0..H,F (t,z)) P := by
    simpa only [intervalIntegral.integral_of_le hH] using hInt.integral_prod_right
  have hZ : Measurable (fun z => Z z H) := (continuous_startFlow_start μ hD hm a H hH H).measurable
  have hLaw : P.map (fun z => Z z H)=outputLaw μ (a+H) :=
    persistence_startFlow_transport μ hD hm hH ⟨hH,le_rfl⟩
  have hEndI : Integrable (fun z => log (normalizer μ (a+H) (Z z H))) P := by
    have hh := integrable_information_log_normalizer μ hμ (a+H)
    rw [← hLaw] at hh
    exact hh.comp_measurable hZ
  have hEndM : AEStronglyMeasurable (fun z => log (normalizer μ (a+H) z))
      (P.map (fun z => Z z H)) := by
    rw [hLaw]
    exact (integrable_information_log_normalizer μ hμ (a+H)).aestronglyMeasurable
  have hEnd : (∫z,log (normalizer μ (a+H) (Z z H)) ∂P)=
      ∫z,log (normalizer μ (a+H) z) ∂outputLaw μ (a+H) := by
    rw [← integral_map hZ.aemeasurable hEndM,hLaw]
  have hSum := integral_congr_ae (ae_of_all P (information_flow_log_increment μ (a:=a) hD hm hH))
  rw [integral_add (f:=fun z => ∫t in 0..H,F (t,z))
    (g:=fun z => log (normalizer μ (a+H) (Z z H))) hPath hEndI,hEnd,hAverage] at hSum
  rw [intervalIntegral.integral_comp_add_left,add_zero] at hSum
  rw [channel_mutual_information_formula μ hμ (a+H),channel_mutual_information_formula μ hμ a]
  linarith

theorem channel_mutual_information_increment (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (a b : ℝ) :
    (channelMutualInformation μ b).toReal-(channelMutualInformation μ a).toReal=
      ∫u in a..b,averagedCovarianceTrace μ u := by
  let D := ∫x : E,‖x‖^2 ∂μ
  have hD : 0≤D := integral_nonneg (fun _ => sq_nonneg _)
  have hX : Integrable (fun x : E => ‖x‖^2) μ := hμ.integrable_norm_pow'
  have hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D := by
    rw [← ofReal_integral_eq_lintegral_ofReal hX
      (ae_of_all μ fun _ => sq_nonneg _)]
  by_cases hab : a≤b
  · simpa only [add_sub_cancel] using
      channel_information_increment_of_moment_bound μ (a:=a) hD hm (sub_nonneg.2 hab)
  · have hba : b≤a := le_of_not_ge hab
    have hh := channel_information_increment_of_moment_bound μ (a:=b) hD hm (sub_nonneg.2 hba)
    simp only [add_sub_cancel] at hh
    rw [intervalIntegral.integral_symm] at hh
    linarith

theorem hasDerivAt_channel_mutual_information (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) :
    HasDerivAt (fun t => (channelMutualInformation μ t).toReal) (averagedCovarianceTrace μ u) u := by
  have hCont := continuous_averagedCovarianceTrace μ
  have hEq : (fun t => (channelMutualInformation μ t).toReal)=
      fun t => (channelMutualInformation μ 0).toReal+∫v in 0..t,averagedCovarianceTrace μ v := by
    funext t
    have hh := channel_mutual_information_increment μ hμ 0 t
    linarith
  rw [hEq]
  exact (intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable 0 u)
    hCont.aestronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt).const_add _

end DiffusionLower.CurrentManuscript
