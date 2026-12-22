import SqrtDiffusion.CurrentMatching.Picard.Neighborhood

/-! Holomorphic continuation and the actual derivative bound for the next
untested iterate, including the boundary of the closed time taper. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem prefix_local_regularity (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k) :
    ∃ U : Set (EuclideanSpace ℝ ι), ∃ V : Set ℂ,
      IsOpen U ∧ IsOpen V ∧ z∈U ∧ P.domain⊆V ∧ Convex ℝ V ∧ (0:ℂ)∈V ∧
      (∀ x∈U, ∀ t∈V, 0<((Complex.exp t)^2).re ∧
        ∀ j<k, channelComplexTiltPartition prior s x (t,centeredPicardIterate prior s x j t)≠0) ∧
      (∀ x∈U, ∀ j≤k, DifferentiableOn ℂ (centeredPicardIterate prior s x j) V) ∧
      (∀ j≤k, ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ ι × ℂ =>
        centeredPicardIterate prior s q.1 j q.2) (U×ˢV)) :=
  picard_prefix_neighborhood prior s z P.domain
    (timeDomain_geometry P.step_pos.le P.taper_pos P.origin_pos).1
    (timeDomain_geometry P.step_pos.le P.taper_pos P.origin_pos).2.1
    (interior_subset (timeDomain_geometry P.step_pos.le P.taper_pos P.origin_pos).2.2) k
    (fun _t ht => centeredPicardTimeDomain_posDamping P.taper_pos.le P.short ht)
    (prefix_partitions prior P s hz k hPrev)

theorem prefix_time_derivative (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) {k : ℕ} (hk : 1≤k) (hPrev : PreviousTests prior P s z k)
    {t : ℂ} (ht : t∈P.domain) :
    HasDerivAt (centeredPicardIterate prior s z k)
      (centeredVelocity prior s z (t,centeredPicardIterate prior s z (k-1) t)) t ∧
      ‖deriv (centeredPicardIterate prior s z k) t‖≤P.A/4 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨U,V,hU,hV,hzU,hTV,hConv,h0,hValid,hHolo,hC1⟩ := prefix_local_regularity prior P s hz (n+1) hPrev
  have hRad (u : ℂ) (hu : u∈V) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : (r:ℂ)*u∈V := by
    simpa only [smul_zero,zero_add,Complex.real_smul] using
      hConv h0 hu (sub_nonneg.mpr hr.2) hr.1 (show 1-r+r=1 by ring)
  have H := hasDerivAt_centeredPicardStep prior s z (centeredPicardIterate prior s z n) V hV hRad
    (hHolo z hzU n (by omega)) (fun u hu => ⟨(hValid z hzU u hu).1,(hValid z hzU u hu).2 n (by omega)⟩) (hTV ht)
  refine ⟨H,?_⟩
  change ‖deriv (centeredPicardStep prior s z (centeredPicardIterate prior s z n)) t‖≤P.A/4
  rw [H.deriv]
  exact (P.velocity prior s hz ht (prefix_radius prior P s hz (n+1) hPrev (by omega) ht)
    ((hPrev n (by omega) t ht).trans (by linarith))).2.1

end SqrtDiffusion.CurrentMatching.Picard
