import SqrtDiffusion.Diffusion.TruncatedReverseField
import SqrtDiffusion.Diffusion.BoundedIntervalODE

/-! # Global continuous-forcing existence by an inactive actual-field truncation -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped ENNReal NNReal
variable {ι : Type*} [Fintype ι]

 def centeredGrowthBound (eta b D T : ℝ) (x : EuclideanSpace ℝ ι) (W : ℝ) : ℝ :=
  gronwallBound ‖x‖ (reverseGrowthConstant eta b D)
    (reverseGrowthConstant eta b D * (1+W)) T

 theorem centeredGrowthBound_nonneg {eta D T W : ℝ} (heta : 0 ≤ eta) (hD : 0 ≤ D)
    (hT : 0 ≤ T) (hW : 0 ≤ W) (b : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ centeredGrowthBound eta b D T x W := by
  apply gronwallBound_nonneg (norm_nonneg x) (reverseGrowthConstant_pos heta hD b).le
  · exact mul_nonneg (reverseGrowthConstant_pos heta hD b).le (by positivity)
  · exact hT

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Every continuous forcing has a global centered solution on the whole finite interval.
The growth bound is obtained before removing the clamp and is independent of its radius. -/
 theorem exists_forced_reverse_centered {D eta a b : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (heta : 0 ≤ eta) (hab : a ≤ b) (x : EuclideanSpace ℝ ι)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) :
    ∃ y : ℝ → EuclideanSpace ℝ ι, y a = x ∧ ContinuousOn y (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt y
        (reverseDrift prior eta t (y t + forcingIncrement hab w t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖y t‖ ≤ centeredGrowthBound eta b D (b-a) x (2*‖w‖)) := by
  let C := reverseGrowthConstant eta b D
  let W := 2*‖w‖
  let G := centeredGrowthBound eta b D (b-a) x W
  let R := G+1
  have hC : 0 ≤ C := (reverseGrowthConstant_pos heta hD b).le
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hG : 0 ≤ G := centeredGrowthBound_nonneg heta hD (sub_nonneg.mpr hab) hW b x
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B : ℝ≥0 := ⟨C*(1+Real.sqrt (Fintype.card ι)*R+W), by positivity⟩
  obtain ⟨K,hK⟩ := exists_truncatedReverseField_lipschitz prior
    (memLp_prior_of_nn_moment prior hm) eta hab w hR
  obtain ⟨y,hy,hc,hd⟩ := exists_bounded_interval_ode
    (truncatedReverseField prior eta hab w R) hab x B K hK
    (fun y => (truncatedReverseField_continuous prior (memLp_prior_of_nn_moment prior hm)
      eta hab w R y).continuousOn)
    (fun t ht y => truncatedReverseField_norm_le prior hD hm heta hab w hR ht.2 y)
  have hgr : ∀ t ∈ Icc a b, ‖y t‖ ≤ gronwallBound ‖x‖ C (C*(1+W)) (t-a) := by
    apply interval_ode_norm_le hc hd
    · exact le_of_eq (congrArg norm hy)
    · intro t ht
      exact truncatedReverseField_linear_growth prior hD hm heta hab w hR ht.2 (y t)
  have hyG : ∀ t ∈ Icc a b, ‖y t‖ ≤ G := by
    intro t ht
    exact (hgr t ht).trans (gronwallBound_mono (norm_nonneg x)
      (mul_nonneg hC (by positivity)) hC (sub_le_sub_right ht.2 a))
  have hinactive : ∀ t ∈ Icc a b, coordinateClamp R (y t) = y t := by
    intro t ht
    exact coordinateClamp_eq_self (y t) ((hyG t ht).trans (by dsimp [R]; linarith))
  refine ⟨y,hy,hc,?_,hyG⟩
  intro t ht
  simpa only [truncatedReverseField, hinactive t ht] using hd t ht

end SqrtDiffusion.Diffusion
