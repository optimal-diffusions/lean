import SqrtDiffusion.CurrentMatching.Picard.Limit

/-! Source size, potential and velocity bounds on the actual holomorphic
Picard limit, as well as on all finite iterates after the retained cutoff. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior Real Filter
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem RetainedLimit.size (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (H : RetainedLimit prior P s z)
    {t : ℂ} (ht : t∈P.domain) : ‖H.curve t‖≤‖t‖*P.A/4 := by
  apply le_of_tendsto ((H.convergence.tendsto_at ht).norm)
  exact Eventually.of_forall fun n => prefix_size prior P s hz n
    (fun j _hj _u hu => H.potential prior P s z j hu) n le_rfl t ht

theorem RetainedLimit.curve_potential (P : Parameters) (s : ℝ) (z : EuclideanSpace ℝ ι)
    (H : RetainedLimit prior P s z) {t : ℂ} (ht : t∈P.domain) :
    Integrable (fun x => exp (centeredPotentialIntegrand prior s z (t,H.curve t) P.p x))
      (SqrtDiffusion.Channel.posterior prior s z) ∧
    centeredPotential prior s z (t,H.curve t) P.p≤P.κ-1 := by
  have hSlice:=centeredPicardLimit_mem_closedSlice prior s z H.convergence ht
    (Eventually.of_forall fun n => H.slices n t ht)
  exact ⟨hSlice.2.1,((centeredPicardSlice_iff_potential prior s z t P.p (P.κ-1) _
    (by linarith [P.exponent]) _ hSlice.2.1).1 hSlice).2⟩

theorem RetainedLimit.velocity (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (H : RetainedLimit prior P s z)
    {t : ℂ} (ht : t∈P.domain) :
    centeredPartition prior s z (t,H.curve t)≠0 ∧
    ‖centeredVelocity prior s z (t,H.curve t)‖≤P.A/4 := by
  have hSize:=H.size prior P s hz ht
  have hTime:=mul_le_mul_of_nonneg_right (P.time_norm ht) P.A_nonneg
  have hRadius : ‖H.curve t‖≤P.h*P.A := by nlinarith [P.step_pos,P.A_nonneg]
  exact ⟨(P.velocity prior s hz ht hRadius ((H.curve_potential prior P s z ht).2.trans (by linarith))).1,
    (P.velocity prior s hz ht hRadius ((H.curve_potential prior P s z ht).2.trans (by linarith))).2.1⟩

theorem RetainedLimit.holomorphic (P : Parameters) (s : ℝ) (z : EuclideanSpace ℝ ι)
    (H : RetainedLimit prior P s z) : DifferentiableOn ℂ H.curve (interior P.domain) :=
  fun _t ht => (H.complex_ode _ ht).differentiableAt.differentiableWithinAt

end SqrtDiffusion.CurrentMatching.Picard
