import SqrtDiffusion.Diffusion.ReversePathMoments
import SqrtDiffusion.Diffusion.BrownianIncrementBounds

/-! # Actual reverse-path increments and genuine L2 drift increments -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian
open scoped ENNReal NNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

def reverseDriftIncrement (s t : Icc a b) (ω : H × VectorPath a b ι) : EuclideanSpace ℝ ι :=
  ∫ u in s.val..t.val,reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)

omit [MeasurableSpace H] in
theorem reverseHistoryValue_sub (s t : Icc a b) (ω : H × VectorPath a b ι) :
    reverseHistoryValue prior hD hm heta hab x t ω-reverseHistoryValue prior hD hm heta hab x s ω=
      reverseDriftIncrement prior hD hm heta hab x s t ω+Real.sqrt (2*eta) • brownianVectorIncrement s t ω := by
  let p := (x ω.1,ω.2)
  have hs := reverseSolutionPath_equation prior hD hm heta hab p s
  have ht := reverseSolutionPath_equation prior hD hm heta hab p t
  have hsplit := intervalIntegral.integral_interval_sub_left
    (reverseSolutionPath_integrable prior hD hm heta hab p a t.val)
    (reverseSolutionPath_integrable prior hD hm heta hab p a s.val)
  change reverseSolutionPath prior hD hm heta hab p t-reverseSolutionPath prior hD hm heta hab p s=_
  rw [ht,hs]
  change _=(∫ u in s.val..t.val,reverseDrift prior eta u
    (forcingExtension hab (reverseSolutionPath prior hD hm heta hab p) u))+
      Real.sqrt (2*eta) • (ω.2 t-ω.2 s)
  rw [← hsplit]
  module

theorem memLp_reverseHistoryValue_two (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s : Icc a b) :
    MemLp (reverseHistoryValue prior hD hm heta hab x s) 2 (μ.prod (vectorPathLaw hab ι)) := by
  apply (memLp_reverseHistoryPath prior hD hm heta hab μ hx hx2).mono
    ((ContinuousMap.measurable_eval s).comp (measurable_reverseHistoryPath prior hD hm heta hab hx)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => ContinuousMap.norm_coe_le_norm (reverseHistoryPath prior hD hm heta hab x ω) s)

omit [MeasurableSpace H] in
theorem reverseDriftIncrement_eq_sub (s t : Icc a b) (ω : H × VectorPath a b ι) :
    reverseDriftIncrement prior hD hm heta hab x s t ω=
      reverseHistoryValue prior hD hm heta hab x t ω-reverseHistoryValue prior hD hm heta hab x s ω-
        Real.sqrt (2*eta) • brownianVectorIncrement s t ω := by
  rw [reverseHistoryValue_sub prior hD hm heta hab x]
  abel

theorem measurable_reverseDriftIncrement (hx : Measurable x) (s t : Icc a b) :
    Measurable (reverseDriftIncrement prior hD hm heta hab x s t) := by
  have he := funext (reverseDriftIncrement_eq_sub prior hD hm heta hab x s t)
  rw [he]
  exact (((adapted_reverseHistoryValue prior hD hm heta hab x hx t).mono
    ((brownianHistoryFiltration hab).le t) (le_refl _)).sub
    ((adapted_reverseHistoryValue prior hD hm heta hab x hx s).mono
      ((brownianHistoryFiltration hab).le s) (le_refl _))).sub
    ((measurable_const (a := Real.sqrt (2*eta))).smul (measurable_brownianVectorIncrement (ι := ι) (H := H) s t))

theorem memLp_reverseDriftIncrement_two (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) :
    MemLp (reverseDriftIncrement prior hD hm heta hab x s t) 2 (μ.prod (vectorPathLaw hab ι)) := by
  have he := funext (reverseDriftIncrement_eq_sub prior hD hm heta hab x s t)
  rw [he]
  exact ((memLp_reverseHistoryValue_two prior hD hm heta hab x μ hx hx2 t).sub
    (memLp_reverseHistoryValue_two prior hD hm heta hab x μ hx hx2 s)).sub
    (((memLp_brownianVectorIncrement_four (ι := ι) hab μ s t).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).const_smul (Real.sqrt (2*eta)))

end SqrtDiffusion.Diffusion
