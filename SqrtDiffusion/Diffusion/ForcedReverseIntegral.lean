import SqrtDiffusion.Diffusion.ForcedReverseExistence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The literal integral equation and its centered derivative -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

 def forcedDriftIntegrand (eta : ℝ) {a b : ℝ} (hab : a ≤ b)
    (z : ForcingPath a b (EuclideanSpace ℝ ι)) (t : ℝ) : EuclideanSpace ℝ ι :=
  reverseDrift prior eta t (forcingExtension hab z t)

 theorem forcedDriftIntegrand_continuous (hprior : MemLp id 2 prior)
    (eta : ℝ) {a b : ℝ} (hab : a ≤ b) (z : ForcingPath a b (EuclideanSpace ℝ ι)) :
    Continuous (forcedDriftIntegrand prior eta hab z) :=
  (continuous_reverseDrift_joint prior hprior eta).comp
    (continuous_id.prodMk (forcingExtension hab z).continuous)

 theorem forcedDriftIntegrand_intervalIntegrable (hprior : MemLp id 2 prior)
    (eta : ℝ) {a b : ℝ} (hab : a ≤ b) (z : ForcingPath a b (EuclideanSpace ℝ ι))
    (s t : ℝ) : IntervalIntegrable (forcedDriftIntegrand prior eta hab z) volume s t :=
  (forcedDriftIntegrand_continuous prior hprior eta hab z).intervalIntegrable s t

/-- A continuous path solves the original equation. No differential property of the forcing
is required or inferred. The integrand's genuine integrability is exported separately. -/
 def IsForcedReversePath (eta : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x : EuclideanSpace ℝ ι) (w z : ForcingPath a b (EuclideanSpace ℝ ι)) : Prop :=
  ∀ t : Icc a b, z t = x + forcingIncrement hab w t +
    ∫ r in a..(t:ℝ), forcedDriftIntegrand prior eta hab z r

 theorem IsForcedReversePath.initial {eta a b : ℝ} {hab : a ≤ b}
    {x : EuclideanSpace ℝ ι} {w z : ForcingPath a b (EuclideanSpace ℝ ι)}
    (hz : IsForcedReversePath prior eta hab x w z) : z ⟨a, le_rfl, hab⟩ = x := by
  simpa only [forcingIncrement_left, add_zero, intervalIntegral.integral_same] using
    hz ⟨a, le_rfl, hab⟩

 theorem IsForcedReversePath.centered_derivative (hprior : MemLp id 2 prior)
    {eta a b : ℝ} {hab : a ≤ b} {x : EuclideanSpace ℝ ι}
    {w z : ForcingPath a b (EuclideanSpace ℝ ι)}
    (hz : IsForcedReversePath prior eta hab x w z) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => forcingExtension hab z r - forcingIncrement hab w r)
      (forcedDriftIntegrand prior eta hab z t) (Icc a b) t := by
  have hc := forcedDriftIntegrand_continuous prior hprior eta hab z
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x
  apply hd.hasDerivWithinAt.congr_of_mem _ ht
  intro r hr
  rw [forcingExtension_of_mem hab z hr, hz ⟨r,hr⟩]
  abel

/-- Integral existence is obtained from the actual global centered solution. -/
 theorem exists_forced_reverse_path {D eta a b : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (heta : 0 ≤ eta) (hab : a ≤ b) (x : EuclideanSpace ℝ ι)
    (w : ForcingPath a b (EuclideanSpace ℝ ι)) :
    ∃ z : ForcingPath a b (EuclideanSpace ℝ ι), IsForcedReversePath prior eta hab x w z ∧
      ∀ t : Icc a b, ‖z t - forcingIncrement hab w t‖ ≤
        centeredGrowthBound eta b D (b-a) x (2*‖w‖) := by
  obtain ⟨y,hy,hc,hd,hG⟩ := exists_forced_reverse_centered prior hD hm heta hab x w
  let z : ForcingPath a b (EuclideanSpace ℝ ι) :=
    ⟨fun t => y t + forcingIncrement hab w t,
      (continuousOn_iff_continuous_domRestrict.mp hc).add ((forcingIncrement hab w).continuous.comp continuous_subtype_val)⟩
  have heq : ∀ t ∈ Icc a b, forcingExtension hab z t = y t + forcingIncrement hab w t := by
    intro t ht
    exact forcingExtension_of_mem hab z ht
  have hi := forcedDriftIntegrand_continuous prior (memLp_prior_of_nn_moment prior hm) eta hab z
  refine ⟨z,?_,?_⟩
  · intro t
    have hsub : Icc a (t:ℝ) ⊆ Icc a b := Icc_subset_Icc_right t.2.2
    have hint : (∫ r in a..(t:ℝ), forcedDriftIntegrand prior eta hab z r) = y t - y a := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1 (hc.mono hsub)
      · intro r hr
        have hri : r ∈ Icc a b := ⟨hr.1.le, hr.2.le.trans t.2.2⟩
        have hder := hasDerivWithinAt_Ici_of_Icc
          (show r ∈ Ico a b from ⟨hr.1.le, hr.2.trans_le t.2.2⟩) (hd r hri)
        simpa only [forcedDriftIntegrand, heq r hri] using hder.mono Ioi_subset_Ici_self
      · exact hi.intervalIntegrable _ _
    change y t + forcingIncrement hab w t = _
    rw [hint, hy]
    abel
  · intro t
    change ‖(y t + forcingIncrement hab w t) - forcingIncrement hab w t‖ ≤ _
    simpa only [add_sub_cancel_right] using hG t t.2

end SqrtDiffusion.Diffusion
