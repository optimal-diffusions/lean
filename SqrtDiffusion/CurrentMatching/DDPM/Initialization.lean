import SqrtDiffusion.CurrentMatching.DDPM.PhysicalBrownian
import SqrtDiffusion.Channel.ObservationTransport

/-! Ideal and Gaussian initial laws under the same DDPM normalization, with
independence of initial state and full Brownian path preserved. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

theorem normalized_initial_law (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (a : ℝ) :
    (dataNoiseOutputLaw prior a).map (fun x => Real.exp a • x)=outputLaw prior a := by
  rw [dataNoiseOutputLaw_eq_map,Measure.map_map (by fun_prop) (noiseScaleEquiv a).measurable]
  have he : (fun x => Real.exp a • noiseScaleEquiv a x)=(id : E → E) := by
    funext x
    simp [noiseScaleEquiv,smul_smul,← Real.exp_add]
  simp only [Function.comp_def]
  rw [he,Measure.map_id]

theorem normalized_initial_brownian_joint (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hab : a≤b) :
    ((dataNoiseOutputLaw prior a).prod (vectorPathLaw (ddpmClock_nonneg hab) ι)).map
      (Prod.map (fun x => Real.exp a • x) (ddpmBrownianPath hab))=
        (outputLaw prior a).prod (vectorPathLaw hab ι) := by
  let : IsProbabilityMeasure (dataNoiseOutputLaw prior a):=by unfold dataNoiseOutputLaw; infer_instance
  rw [← Measure.map_prod_map _ _ (by fun_prop) (measurable_ddpmBrownianPath hab),
    normalized_initial_law,ddpmBrownianPath_law]

theorem sqrt_terminalVariance (a : ℝ) : Real.sqrt (ddpmTerminalVariance a)=Real.exp (-a) := by
  have he : ddpmTerminalVariance a=(Real.exp (-a))^2 := by
    rw [ddpmTerminalVariance,show -2*a=(-a)+(-a) by ring,Real.exp_add,pow_two]
  rw [he,Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem normalized_gaussian_initial (a : ℝ) :
    ((stdGaussian E).map (fun g => Real.sqrt (ddpmTerminalVariance a) • g)).map
      (fun x => Real.exp a • x)=stdGaussian E := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun g : E => Real.exp a • (Real.sqrt (ddpmTerminalVariance a) • g))=id := by
    funext g
    rw [sqrt_terminalVariance,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    rfl
  simp only [Function.comp_def]
  rw [he,Measure.map_id]

end SqrtDiffusion.CurrentMatching.DDPM
