import DiffusionLower.Dense.PhysicalChannel
import DiffusionLower.Model.RevisedPromises
import DiffusionLower.Smoothness.Reference

/-! Positive-variance joint smoothness of the true score of the actual
compactly supported hard prior. No assumption is made on the density
or smoothness of the prior itself. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1200000

theorem exactScore_joint_smooth_of_bounded_prior {d : ℕ}
    (P : Measure (Euc d)) [IsProbabilityMeasure P] {R : ℝ}
    (hR : ∀ᵐ x ∂P, ‖x‖≤R) :
    IsSmoothField d (exactScore P) := by
  let B := Metric.closedBall (0:Euc d) R
  have hB : IsCompact B := isCompact_closedBall _ _
  have hPB : P Bᶜ=0 := by
    apply ae_iff.1
    simpa [B,Metric.mem_closedBall,dist_zero_right] using hR
  let V := Euc d
  let U := positiveTime d
  have hS : IsOpen U := isOpen_positiveTime d
  let f : ℝ × V → ℝ := fun p => smoothedDensity P p.1 p.2
  have hf : ContDiffOn ℝ ∞ f U :=
    contDiffOn_integral_of_compact_carrier hS hB hPB
      (fun p y => gaussianKernel d p.1 (p.2-y)) (contDiffOn_kernel_sub d)
  let g : ℝ × V → V := fun p => ∫ y, gaussianKernel d p.1 (p.2-y) • y ∂P
  have hg : ContDiffOn ℝ ∞ g U := by
    apply contDiffOn_integral_of_compact_carrier hS hB hPB
    exact (contDiffOn_kernel_sub d).smul contDiff_snd.contDiffOn
  have hp : ContDiffOn ℝ ∞ (fun p => (f p)⁻¹ • g p) U :=
    (hf.inv (fun p hp => (Dense.PhysicalChannel.smoothedDensity_pos P hp p.2).ne')).smul hg
  have hLp : MemLp id 2 P := MemLp.of_bound (by fun_prop) R hR
  have H : ContDiffOn ℝ ∞ (fun p : ℝ × V => p.1⁻¹ • ((f p)⁻¹ • g p-p.2)) U :=
    (contDiff_fst.contDiffOn.inv (fun _ hp => ne_of_gt hp)).smul (hp.sub contDiff_snd.contDiffOn)
  apply H.congr
  intro p hp
  exact (Dense.PhysicalChannel.exactScore_eq P hLp hp p.2).trans
    (congrArg (fun x : V => p.1⁻¹ • (x-p.2))
      (Dense.posteriorMean_eq_weighted_integral P hLp hp p.2))

end
end DiffusionLower.Revision20261203
