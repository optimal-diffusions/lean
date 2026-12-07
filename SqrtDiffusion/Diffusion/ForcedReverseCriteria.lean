import SqrtDiffusion.Diffusion.ForcedReversePath

/-! # Direct verification of continuous candidate paths and the singleton boundary -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

 theorem isForcedReversePath_of_centered_derivative (hprior : MemLp id 2 prior)
    {eta a b : ℝ} (hab : a ≤ b) (x : EuclideanSpace ℝ ι)
    (w z : ForcingPath a b (EuclideanSpace ℝ ι))
    (hi : z ⟨a,le_rfl,hab⟩ = x)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt
      (fun r => forcingExtension hab z r - forcingIncrement hab w r)
      (forcedDriftIntegrand prior eta hab z t) (Icc a b) t) :
    IsForcedReversePath prior eta hab x w z := by
  let Y := fun r => forcingExtension hab z r - forcingIncrement hab w r
  have hc : Continuous Y := (forcingExtension hab z).continuous.sub (forcingIncrement hab w).continuous
  have hint := forcedDriftIntegrand_continuous prior hprior eta hab z
  intro t
  have heq : (∫ r in a..(t:ℝ), forcedDriftIntegrand prior eta hab z r) = Y t - Y a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1 hc.continuousOn
    · intro r hr
      have hri : r ∈ Icc a b := ⟨hr.1.le,hr.2.le.trans t.2.2⟩
      exact (hasDerivWithinAt_Ici_of_Icc ⟨hr.1.le,hr.2.trans_le t.2.2⟩ (hd r hri)).mono Ioi_subset_Ici_self
    · exact hint.intervalIntegrable _ _
  rw [heq]
  dsimp [Y]
  rw [forcingExtension_of_mem hab z t.2,forcingExtension_of_mem hab z ⟨le_rfl,hab⟩,
    hi]
  abel

 theorem forcedReversePath_singleton {D eta a : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (heta : 0 ≤ eta) (x : EuclideanSpace ℝ ι) (w : ForcingPath a a (EuclideanSpace ℝ ι)) :
    forcedReversePath prior hD hm heta le_rfl (x,w) = ContinuousMap.const _ x := by
  apply ContinuousMap.ext
  intro t
  have ht : t = ⟨a,le_rfl,le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
  subst t
  exact forcedReversePath_initial prior hD hm heta le_rfl (x,w)

end SqrtDiffusion.Diffusion
