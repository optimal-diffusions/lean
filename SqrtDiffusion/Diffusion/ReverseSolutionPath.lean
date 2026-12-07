import SqrtDiffusion.Diffusion.ForcedReverseContinuity
import SqrtDiffusion.Diffusion.ForcedReverseRestart
import SqrtDiffusion.Diffusion.ForcedReverseCriteria
import SqrtDiffusion.Diffusion.BrownianVectorRestriction

/-! # The actual reverse path driven by the constructed standard Brownian input

The deterministic map scales its continuous input exactly once. Its all-time
integral equation is proved before placing any probability law on that input.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hab : a ≤ b)

def reverseSolutionPath (p : EuclideanSpace ℝ ι × VectorPath a b ι) : VectorPath a b ι :=
  forcedReversePath prior hD hm heta hab (p.1, Real.sqrt (2*eta) • p.2)

theorem continuous_reverseSolutionPath : Continuous (reverseSolutionPath prior hD hm heta hab) :=
  (continuous_forcedReversePath prior hD hm heta hab).comp
    (continuous_fst.prodMk (continuous_snd.const_smul (Real.sqrt (2*eta))))

theorem measurable_reverseSolutionPath : Measurable (reverseSolutionPath prior hD hm heta hab) :=
  (continuous_reverseSolutionPath prior hD hm heta hab).measurable

theorem reverseSolutionPath_isSolution (p : EuclideanSpace ℝ ι × VectorPath a b ι) :
    IsForcedReversePath prior eta hab p.1 (Real.sqrt (2*eta) • p.2)
      (reverseSolutionPath prior hD hm heta hab p) :=
  forcedReversePath_isSolution prior hD hm heta hab _

theorem reverseSolutionPath_equation (p : EuclideanSpace ℝ ι × VectorPath a b ι)
    (t : Icc a b) :
    reverseSolutionPath prior hD hm heta hab p t = p.1 +
      Real.sqrt (2*eta) • (p.2 t - p.2 ⟨a,le_rfl,hab⟩) +
      ∫ r in a..(t:ℝ), reverseDrift prior eta r
        (forcingExtension hab (reverseSolutionPath prior hD hm heta hab p) r) := by
  have h := reverseSolutionPath_isSolution prior hD hm heta hab p t
  have he : forcingIncrement hab (Real.sqrt (2*eta) • p.2) t =
      Real.sqrt (2*eta) • (p.2 t-p.2 ⟨a,le_rfl,hab⟩) := by
    rw [forcingIncrement_apply,forcingExtension_of_mem hab _ t.2,
      forcingExtension_of_mem hab _ ⟨le_rfl,hab⟩]
    change Real.sqrt (2*eta) • p.2 t - Real.sqrt (2*eta) • p.2 ⟨a,le_rfl,hab⟩ = _
    rw [smul_sub]
  simpa only [he,forcedDriftIntegrand] using h

theorem reverseSolutionPath_integrable (p : EuclideanSpace ℝ ι × VectorPath a b ι)
    (s t : ℝ) : IntervalIntegrable (fun r => reverseDrift prior eta r
      (forcingExtension hab (reverseSolutionPath prior hD hm heta hab p) r)) volume s t :=
  forcedDriftIntegrand_intervalIntegrable prior (memLp_prior_of_nn_moment prior hm)
    eta hab (reverseSolutionPath prior hD hm heta hab p) s t

theorem reverseSolutionPath_initial (p : EuclideanSpace ℝ ι × VectorPath a b ι) :
    reverseSolutionPath prior hD hm heta hab p ⟨a,le_rfl,hab⟩ = p.1 :=
  forcedReversePath_initial prior hD hm heta hab _

theorem reverseSolutionPath_eq_of_isSolution (p : EuclideanSpace ℝ ι × VectorPath a b ι)
    {z : VectorPath a b ι}
    (hz : IsForcedReversePath prior eta hab p.1 (Real.sqrt (2*eta) • p.2) z) :
    reverseSolutionPath prior hD hm heta hab p = z :=
  forcedReversePath_eq_of_isSolution prior hD hm heta hab _ hz

theorem measurable_reverseSolutionPath_eval (t : Icc a b) :
    Measurable (fun p => reverseSolutionPath prior hD hm heta hab p t) :=
  (ContinuousMap.measurable_eval t).comp (measurable_reverseSolutionPath prior hD hm heta hab)

/-- A single Brownian null set suffices for the entire integral equation. -/
theorem reverseSolutionPath_ae_equation (x : EuclideanSpace ℝ ι) :
    ∀ᵐ w ∂vectorPathLaw hab ι, ∀ t : Icc a b,
      reverseSolutionPath prior hD hm heta hab (x,w) t = x + Real.sqrt (2*eta) • w t +
        ∫ r in a..(t:ℝ), reverseDrift prior eta r
          (forcingExtension hab (reverseSolutionPath prior hD hm heta hab (x,w)) r) := by
  filter_upwards [vectorPathLaw_initial (ι := ι) hab] with w hw
  intro t
  simpa only [hw,sub_zero] using reverseSolutionPath_equation prior hD hm heta hab (x,w) t

theorem reverseSolutionPath_singleton (x : EuclideanSpace ℝ ι) (w : VectorPath a a ι) :
    reverseSolutionPath prior hD hm heta le_rfl (x,w) = ContinuousMap.const _ x :=
  forcedReversePath_singleton prior hD hm heta x _

theorem reverseSolutionPath_zero_eta (x : EuclideanSpace ℝ ι) (w : VectorPath a b ι) :
    reverseSolutionPath prior hD hm (eta := 0) (by norm_num) hab (x,w) =
      forcedReversePath prior hD hm (eta := 0) (by norm_num) hab (x,0) := by
  apply congrArg (fun v : VectorPath a b ι =>
    forcedReversePath prior hD hm (eta := 0) (by norm_num) hab (x,v))
  apply ContinuousMap.ext
  intro t
  apply PiLp.ext
  intro i
  change Real.sqrt (2*0) * w t i = 0
  norm_num

end SqrtDiffusion.Diffusion
