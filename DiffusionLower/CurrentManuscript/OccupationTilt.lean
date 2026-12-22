import DiffusionLower.CurrentManuscript.OccupationPotential
import SqrtDiffusion.November.PhysicalScaledOccupationDrift

/-! The source's changed posterior, actual centered-signal mean and covariance trace. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 700000

theorem occupation_noisier_eq_actual_tilt (μ : Measure E) [IsProbabilityMeasure μ]
    (ε s u : ℝ) (hs : 0<s) (hprec : s^2=1-ε) (z : E) :
    posterior μ (u+log s) (s • z)=
      (posterior μ u z).tilted (fun x => ε*Occupation.chi μ u z x) := by
  have he1 : ε<1 := by nlinarith [sq_pos_of_pos hs]
  have hsqrt : sqrt (1-ε)=s := by rw [← hprec,sqrt_sq hs.le]
  simpa only [Occupation.noisier,hsqrt] using Occupation.noisier_eq_tilted μ u z he1

theorem occupation_tilted_covariance_trace (μ : Measure E) [IsProbabilityMeasure μ]
    (u s : ℝ) (hs : 0<s) (z : E) :
    let ν := posterior μ (u+log s) (s • z)
    let U := posteriorFluctuation μ u z
    let P := ν.map U
    let C := InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin P)
    (∫x,U x ∂ν)=noisierMeanOffset μ s u z ∧
      operatorTrace (posteriorCovariance μ (u+log s) (s • z))=s^2*operatorTrace C := by
  intro ν U P C
  obtain ⟨hU,hMean,hSq⟩ := occupation_tilted_signal_moments μ u s hs z
  have hMeas : Measurable U := by
    change Measurable (fun x : E => exp u • x-posteriorMean μ u z)
    fun_prop
  let _ : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).2 inferInstance
  have hP : MemLp (id : E → E) 2 P := by
    change MemLp id 2 (ν.map U)
    exact (memLp_map_measure_iff (by fun_prop) hMeas.aemeasurable).2 hU
  refine ⟨hMean,?_⟩
  have hTrace := trace_centered_covariance P hP
  change operatorTrace C=(∫x,‖x‖^2 ∂ν.map U)-‖∫x,x ∂ν.map U‖^2 at hTrace
  rw [integral_map hMeas.aemeasurable (by fun_prop),integral_map hMeas.aemeasurable (by fun_prop),hMean,hSq] at hTrace
  have hs0 : s^2≠0 := pow_ne_zero 2 hs.ne'
  field_simp [hs0] at hTrace
  nlinarith

end DiffusionLower.CurrentManuscript
