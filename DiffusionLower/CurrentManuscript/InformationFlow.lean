import DiffusionLower.CurrentManuscript.InformationKL
import SqrtDiffusion.November.PersistenceStartTransport
import SqrtDiffusion.Channel.IntegratedEnergy

/-! Exact log-normalizer increments averaged along the actual deterministic mean flow. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 300000

theorem information_flow_log_increment (μ : Measure E) [IsProbabilityMeasure μ]
    {D a H : ℝ} (hD : 0≤D) (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hH : 0≤H) (z : E) :
    log (normalizer μ a z)=
      (∫t in 0..H,operatorTrace (posteriorCovariance μ (a+t) (startFlow μ hD hm a H hH z t)))+
        log (normalizer μ (a+H) (startFlow μ hD hm a H hH z H)) := by
  have hh := persistence_flow_normalizer_ratio μ (s:=a) hD hm hH (show H∈Icc 0 H from ⟨hH,le_rfl⟩) z
  have h := congrArg log hh
  rw [log_mul (exp_ne_zero _) (normalizer_pos μ _ _).ne',log_exp] at h
  exact h

theorem information_flow_trace_average (μ : Measure E) [IsProbabilityMeasure μ]
    {D a H : ℝ} (hD : 0≤D) (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hH : 0≤H) :
    let Z := startFlow μ hD hm a H hH
    let T := volume.restrict (Ioc 0 H)
    let P := outputLaw μ a
    let F : ℝ × E → ℝ := fun p => operatorTrace (posteriorCovariance μ (a+p.1) (Z p.2 p.1))
    Integrable F (T.prod P) ∧
      (∫z,(∫t in 0..H,F (t,z)) ∂P)=∫t in 0..H,averagedCovarianceTrace μ (a+t) := by
  intro Z T P F
  have hμ := SqrtDiffusion.Diffusion.memLp_prior_of_nn_moment μ hm
  have hZ : Continuous (fun p : ℝ × E => Z p.2 p.1) := by
    change Continuous ((fun p : E × ℝ => startFlow μ hD hm a H hH p.1 p.2) ∘ Prod.swap)
    exact (continuous_startFlow_pair μ hD hm a H hH).comp continuous_swap
  let f : ℝ × E → ℝ × E := fun p => (a+p.1,Z p.2 p.1)
  have hf : Continuous f := (continuous_const.add continuous_fst).prodMk hZ
  have hCov : Continuous (fun p : ℝ × E => posteriorCovariance μ (a+p.1) (Z p.2 p.1)) := by
    change Continuous ((fun p : ℝ × E => posteriorCovariance μ p.1 p.2) ∘ f)
    exact (occupation_contDiff_covariance μ hμ).continuous.comp hf
  have hF : Continuous F := by
    change Continuous (operatorTrace ∘ (fun p : ℝ × E => posteriorCovariance μ (a+p.1) (Z p.2 p.1)))
    exact operatorTrace.continuous.comp hCov
  have hZt (t : ℝ) : Measurable (fun z => Z z t) :=
    (continuous_startFlow_start μ hD hm a H hH t).measurable
  have hTrace (t : ℝ) : Measurable (fun z => operatorTrace (posteriorCovariance μ (a+t) z)) :=
    (operatorTrace.continuous.comp
      ((occupation_contDiff_covariance μ hμ).continuous.comp (continuous_const.prodMk continuous_id))).measurable
  have hLaw {t : ℝ} (ht : t∈Icc 0 H) : P.map (fun z => Z z t)=outputLaw μ (a+t) :=
    persistence_startFlow_transport μ hD hm hH ht
  have hInt {t : ℝ} (ht : t∈Icc 0 H) : Integrable (fun z => F (t,z)) P := by
    have hh : Integrable (fun z => operatorTrace (posteriorCovariance μ (a+t) z))
        (P.map (fun z => Z z t)) := (hLaw ht).symm ▸ integrable_trace_posteriorCovariance μ (a+t)
    exact hh.comp_measurable (hZt t)
  have hMean {t : ℝ} (ht : t∈Icc 0 H) : (∫z,F (t,z) ∂P)=averagedCovarianceTrace μ (a+t) := by
    change (∫z,operatorTrace (posteriorCovariance μ (a+t) (Z z t)) ∂P)=_
    rw [← integral_map (hZt t).aemeasurable (hTrace t).aestronglyMeasurable,hLaw ht]
    rfl
  have hMeanNorm {t : ℝ} (ht : t∈Icc 0 H) :
      (∫z,‖F (t,z)‖ ∂P)=averagedCovarianceTrace μ (a+t) := by
    have hn (z : E) : ‖F (t,z)‖=F (t,z) := Real.norm_of_nonneg (trace_posteriorCovariance_nonneg μ _ _)
    simp_rw [hn]
    exact hMean ht
  have hAvg : Integrable (fun t => averagedCovarianceTrace μ (a+t)) T :=
    (((continuous_averagedCovarianceTrace μ).comp (continuous_const.add continuous_id)).intervalIntegrable 0 H).1
  have hTime : ∀ᵐ t ∂T,t∈Ioc 0 H := ae_restrict_mem measurableSet_Ioc
  have hProd : Integrable F (T.prod P) := by
    apply (integrable_prod_iff hF.measurable.aestronglyMeasurable).2
    refine ⟨hTime.mono (fun t ht => hInt ⟨ht.1.le,ht.2⟩),?_⟩
    apply hAvg.congr
    filter_upwards [hTime] with t ht
    exact (hMeanNorm ⟨ht.1.le,ht.2⟩).symm
  refine ⟨hProd,?_⟩
  simp only [intervalIntegral.integral_of_le hH]
  rw [← integral_integral_swap hProd]
  apply integral_congr_ae
  filter_upwards [hTime] with t ht
  exact hMean ⟨ht.1.le,ht.2⟩

end DiffusionLower.CurrentManuscript
