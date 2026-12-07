import SqrtDiffusion.Diffusion.ForcedReverseUniqueness

/-! # The canonical continuous-forcing path, obtained from proved existence and uniqueness -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hab : a ≤ b)

 def forcedReversePath (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι)) :
    ForcingPath a b (EuclideanSpace ℝ ι) :=
  Classical.choose (exists_forced_reverse_path prior hD hm heta hab p.1 p.2)

 theorem forcedReversePath_isSolution
    (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι)) :
    IsForcedReversePath prior eta hab p.1 p.2 (forcedReversePath prior hD hm heta hab p) :=
  (Classical.choose_spec (exists_forced_reverse_path prior hD hm heta hab p.1 p.2)).1

 theorem forcedReversePath_centered_bound
    (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι)) (t : Icc a b) :
    ‖forcedReversePath prior hD hm heta hab p t - forcingIncrement hab p.2 t‖ ≤
      centeredGrowthBound eta b D (b-a) p.1 (2*‖p.2‖) :=
  (Classical.choose_spec (exists_forced_reverse_path prior hD hm heta hab p.1 p.2)).2 t

 theorem forcedReversePath_initial
    (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι)) :
    forcedReversePath prior hD hm heta hab p ⟨a,le_rfl,hab⟩ = p.1 :=
  (forcedReversePath_isSolution prior hD hm heta hab p).initial prior

 theorem forcedReversePath_eq_of_isSolution
    (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι))
    {z : ForcingPath a b (EuclideanSpace ℝ ι)} (hz : IsForcedReversePath prior eta hab p.1 p.2 z) :
    forcedReversePath prior hD hm heta hab p = z :=
  (forcedReversePath_isSolution prior hD hm heta hab p).unique prior
    (memLp_prior_of_nn_moment prior hm) hz

 theorem forcedReversePath_norm_le
    (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι)) :
    ‖forcedReversePath prior hD hm heta hab p‖ ≤
      centeredGrowthBound eta b D (b-a) p.1 (2*‖p.2‖) + 2*‖p.2‖ := by
  apply (ContinuousMap.norm_le _ (by
    have h := centeredGrowthBound_nonneg heta hD (sub_nonneg.mpr hab)
      (show 0 ≤ 2*‖p.2‖ by positivity) b p.1
    positivity)).mpr
  intro t
  calc
    _ ≤ ‖forcedReversePath prior hD hm heta hab p t - forcingIncrement hab p.2 t‖ +
        ‖forcingIncrement hab p.2 t‖ := by simpa only [sub_add_cancel] using norm_add_le (forcedReversePath prior hD hm heta hab p t - forcingIncrement hab p.2 t) (forcingIncrement hab p.2 t)
    _ ≤ _ := add_le_add (forcedReversePath_centered_bound prior hD hm heta hab p t)
      (forcingIncrement_norm_le hab p.2 t)

 theorem forcedReversePath_centered_derivative
    (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι))
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => forcingExtension hab (forcedReversePath prior hD hm heta hab p) r -
      forcingIncrement hab p.2 r)
      (forcedDriftIntegrand prior eta hab (forcedReversePath prior hD hm heta hab p) t)
      (Icc a b) t :=
  (forcedReversePath_isSolution prior hD hm heta hab p).centered_derivative prior
    (memLp_prior_of_nn_moment prior hm) ht

 theorem forcedReversePath_centered_hasDerivAt
    (p : EuclideanSpace ℝ ι × ForcingPath a b (EuclideanSpace ℝ ι))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => forcingExtension hab (forcedReversePath prior hD hm heta hab p) r -
      forcingIncrement hab p.2 r)
      (forcedDriftIntegrand prior eta hab (forcedReversePath prior hD hm heta hab p) t) t :=
  (forcedReversePath_centered_derivative prior hD hm heta hab p ⟨ht.1.le,ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

end SqrtDiffusion.Diffusion
