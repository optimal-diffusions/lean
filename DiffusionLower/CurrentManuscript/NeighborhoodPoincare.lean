import DiffusionLower.Cloud.RevisedPosterior
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! The source posterior Poincare inequality for tests smooth only on an
open neighborhood of the actual closed public ball. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff Manifold
namespace DiffusionLower.CurrentManuscript
open Cloud.Revised

/-- Source `eq:posterior-poincare`, with precisely neighborhood smoothness.
The test may be arbitrary away from the specified neighborhood. -/
theorem variance_le_posterior_neighborhood {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : Euc m) {U : Set (Euc m)} (hU : IsOpen U)
    (hball : publicBall m ⊆ U) {f : Euc m → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    variance f (posterior m t x) ≤
      (t/(1+t)) * ∫ y, ‖gradient f y‖^2 ∂posterior m t x := by
  have hd : Disjoint Uᶜ (publicBall m) := disjoint_left.mpr fun y hy hyball => hy (hball hyball)
  obtain ⟨χ,hzero,hone,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ,Euc m)) hU.isClosed_compl (show IsClosed (publicBall m) from Metric.isClosed_closedBall) hd (n:=(⊤ : ℕ∞))
  have hχ : ContDiff ℝ ∞ (χ : Euc m → ℝ) := χ.contMDiff.contDiff
  let g : Euc m → ℝ := fun y => χ y*f y
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
    · have he : g =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hy)] with z hz
        simp [g,hz]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have heq (y : Euc m) (hy : y ∈ publicBall m) : g =ᶠ[𝓝 y] f := by
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet hy)] with z hz
    simp [g,hz]
  have hae : ∀ᵐ y ∂posterior m t x, y ∈ publicBall m := by
    rw [posterior_eq_ballCond ht hm x]
    exact ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  have hgf : g =ᵐ[posterior m t x] f := by
    filter_upwards [hae] with y hy
    exact (heq y hy).eq_of_nhds
  have hgrad : (fun y => ‖gradient g y‖^2) =ᵐ[posterior m t x]
      (fun y => ‖gradient f y‖^2) := by
    filter_upwards [hae] with y hy
    rw [(heq y hy).gradient_eq]
  have h := variance_le_posterior hm ht x hg
  rw [variance_congr hgf,integral_congr_ae hgrad] at h
  exact h

end DiffusionLower.CurrentManuscript
