import SqrtDiffusion.CurrentMatching.Picard.Parameters
import SqrtDiffusion.CurrentMatching.Picard.FullDomain
import SqrtDiffusion.Predictor.NovemberPicardJointSpatial

/-! Bootstrap using exactly the first k potential tests at kappa-1.
No test is imposed on the k-th iterate. Genuine integrability is exported. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def PreviousTests (P : Parameters) (s : ℝ) (z : EuclideanSpace ℝ ι) (k : ℕ) : Prop :=
  ∀ j<k, ∀ t∈P.domain, centeredPotential prior s z (t,centeredPicardIterate prior s z j t) P.p≤P.κ-1

theorem prefix_size (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k) :
    ∀ j≤k, ∀ t∈P.domain, ‖centeredPicardIterate prior s z j t‖≤‖t‖*P.A/4 := by
  have hRad := (centeredPicardTimeDomain_radial P.h P.γ P.τ P.step_pos.le P.taper_pos P.origin_pos).2.1
  intro j
  induction j with
  | zero =>
      intro _ t _
      change ‖(0:EuclideanSpace ℂ ι)‖≤_
      simp only [norm_zero]
      exact div_nonneg (mul_nonneg (norm_nonneg _) P.A_nonneg) (by norm_num)
  | succ j ih =>
      intro hj t ht
      change ‖centeredPicardStep prior s z (centeredPicardIterate prior s z j) t‖≤_
      have H := norm_centeredPicardStep_le prior s z (centeredPicardIterate prior s z j) t
        (A:=P.A/4) (fun r hr => ?_)
      · simpa only [mul_div_assoc] using H
      have hv := hRad t ht r hr
      have hSize := ih (by omega) _ hv
      have hRadius : ‖centeredPicardIterate prior s z j ((r:ℂ)*t)‖≤P.h*P.A := by
        have H1 := mul_le_mul_of_nonneg_right (P.time_norm hv) P.A_nonneg
        nlinarith [P.step_pos,P.A_nonneg]
      exact (P.velocity prior s hz hv hRadius ((hPrev j (by omega) _ hv).trans (by linarith))).2.1

theorem prefix_radius (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k)
    {j : ℕ} (hj : j≤k) {t : ℂ} (ht : t∈P.domain) :
    ‖centeredPicardIterate prior s z j t‖≤P.h*P.A := by
  have H := prefix_size prior P s hz k hPrev j hj t ht
  have H1 := mul_le_mul_of_nonneg_right (P.time_norm ht) P.A_nonneg
  nlinarith [P.step_pos,P.A_nonneg]

theorem prefix_partitions (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k) :
    ∀ j<k, ∀ t∈P.domain, channelComplexTiltPartition prior s z (t,centeredPicardIterate prior s z j t)≠0 := by
  intro j hj t ht
  apply (centeredPartition_ne_zero_iff prior s z _).1
  exact (P.velocity prior s hz ht (prefix_radius prior P s hz k hPrev hj.le ht)
    ((hPrev j hj t ht).trans (by linarith))).1

theorem prefix_joint_C1 (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k) :
    ∀ j≤k, ∀ t∈P.domain, ContDiffAt ℝ 1
      (fun q : EuclideanSpace ℝ ι × ℂ => centeredPicardIterate prior s q.1 j q.2) (z,t) :=
  contDiffAt_centeredPicardIterate_joint prior s z P.domain k
    (centeredPicardTimeDomain_radial P.h P.γ P.τ P.step_pos.le P.taper_pos P.origin_pos).2.1
    (fun _t ht => centeredPicardTimeDomain_posDamping P.taper_pos.le P.short ht)
    (prefix_partitions prior P s hz k hPrev)

theorem prefix_integrable (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k) :
    ∀ j<k, ∀ t∈P.domain,
      IntervalIntegrable (centeredPicardIntegrand prior s z (centeredPicardIterate prior s z j) t) volume 0 1 := by
  intro j hj t ht
  have hRad := (centeredPicardTimeDomain_radial P.h P.γ P.τ P.step_pos.le P.taper_pos P.origin_pos).2.1
  have hCont : ContinuousOn (centeredPicardIterate prior s z j) P.domain := by
    intro u hu
    have H := prefix_joint_C1 prior P s hz k hPrev j hj.le u hu
    exact (H.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  exact intervalIntegrable_centeredPicardIntegrand prior s z _ t P.domain hCont (hRad t ht)
    (fun r hr => ⟨centeredPicardTimeDomain_posDamping P.taper_pos.le P.short (hRad t ht r hr),
      prefix_partitions prior P s hz k hPrev j hj _ (hRad t ht r hr)⟩)

end SqrtDiffusion.CurrentMatching.Picard
