import SqrtDiffusion.Diffusion.ForcingRestriction
import SqrtDiffusion.Diffusion.ForcedReversePath

/-! # Deterministic restriction, restart and prefix nonanticipation -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

 theorem IsForcedReversePath.change_forcing {eta a b : ℝ} {hab : a ≤ b}
    {x : EuclideanSpace ℝ ι} {w v z : ForcingPath a b (EuclideanSpace ℝ ι)}
    (hz : IsForcedReversePath prior eta hab x w z)
    (h : ∀ t : Icc a b, forcingIncrement hab w t = forcingIncrement hab v t) :
    IsForcedReversePath prior eta hab x v z := by
  intro t
  rw [← h t]
  exact hz t

variable {D eta a b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hab : a ≤ b)

 theorem forcedReversePath_eq_of_increments (x : EuclideanSpace ℝ ι)
    (w v : ForcingPath a b (EuclideanSpace ℝ ι))
    (h : ∀ t : Icc a b, forcingIncrement hab w t = forcingIncrement hab v t) :
    forcedReversePath prior hD hm heta hab (x,w) = forcedReversePath prior hD hm heta hab (x,v) := by
  exact ((forcedReversePath_isSolution prior hD hm heta hab (x,w)).change_forcing prior h).unique prior
    (memLp_prior_of_nn_moment prior hm) (forcedReversePath_isSolution prior hD hm heta hab (x,v))

 theorem forcedReversePath_constant_shift (x q : EuclideanSpace ℝ ι)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) :
    forcedReversePath prior hD hm heta hab (x,w + ContinuousMap.const _ q) =
      forcedReversePath prior hD hm heta hab (x,w) := by
  apply forcedReversePath_eq_of_increments prior hD hm heta hab
  intro t
  change (w _ + q) - (w _ + q) = w _ - w _
  abel

/-- The interval is restarted at the actual returned point with the same fixed eta.
The new forcing is automatically normalized by its own left-endpoint increment. -/
 theorem forcedReversePath_restriction (x : EuclideanSpace ℝ ι)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) {c d : ℝ}
    (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d) :
    forcingRestriction hac hdb (forcedReversePath prior hD hm heta hab (x,w)) =
      forcedReversePath prior hD hm heta hcd
        (forcedReversePath prior hD hm heta hab (x,w) ⟨c,hac,hcd.trans hdb⟩,
          forcingRestriction hac hdb w) := by
  exact ((forcedReversePath_isSolution prior hD hm heta hab (x,w)).restriction prior
    (memLp_prior_of_nn_moment prior hm) hac hdb hcd).unique prior
    (memLp_prior_of_nn_moment prior hm)
    (forcedReversePath_isSolution prior hD hm heta hcd _)

 theorem forcedReversePath_prefix (x : EuclideanSpace ℝ ι)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) {c : ℝ} (hc : c ∈ Icc a b) :
    forcingRestriction le_rfl hc.2 (forcedReversePath prior hD hm heta hab (x,w)) =
      forcedReversePath prior hD hm heta hc.1 (x,forcingRestriction le_rfl hc.2 w) := by
  have h := forcedReversePath_restriction prior hD hm heta hab x w le_rfl hc.2 hc.1
  simpa only [forcedReversePath_initial] using h

 theorem forcedReversePath_nonanticipation (x : EuclideanSpace ℝ ι)
    (w v : ForcingPath a b (EuclideanSpace ℝ ι)) {c : ℝ} (hc : c ∈ Icc a b)
    (h : ∀ t ∈ Icc a c, forcingIncrement hab w t = forcingIncrement hab v t) :
    forcingRestriction le_rfl hc.2 (forcedReversePath prior hD hm heta hab (x,w)) =
      forcingRestriction le_rfl hc.2 (forcedReversePath prior hD hm heta hab (x,v)) := by
  rw [forcedReversePath_prefix prior hD hm heta hab x w hc,
    forcedReversePath_prefix prior hD hm heta hab x v hc]
  apply forcedReversePath_eq_of_increments prior hD hm heta hc.1
  intro t
  have ht : (t:ℝ) ∈ Icc a b := ⟨t.2.1,t.2.2.trans hc.2⟩
  have hi := h t t.2
  rw [forcingRestriction_increment le_rfl hc.2 hc.1 w t,
    forcingRestriction_increment le_rfl hc.2 hc.1 v t]
  simpa only [forcingIncrement_apply,
    forcingExtension_of_mem hab w ht,forcingExtension_of_mem hab v ht,
    forcingExtension_of_mem hab w ⟨le_rfl,hab⟩,
    forcingExtension_of_mem hab v ⟨le_rfl,hab⟩] using hi

end SqrtDiffusion.Diffusion
