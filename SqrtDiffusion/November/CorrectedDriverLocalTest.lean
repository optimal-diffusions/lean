import SqrtDiffusion.November.CorrectedDriverLocalMass
import SqrtDiffusion.November.PhysicalSpatialStein

set_option warningAsError true
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Real Set Filter Metric Function
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology NNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Multiplication by a smooth spatial cutoff turns a bounded, locally
Lipschitz test into a globally Lipschitz compactly supported test. -/
theorem cutoff_lipschitz (f χ : E→ℝ) {B : ℝ} (bf : ∀ z, ‖f z‖≤B)
    (loc : ∀ R : ℝ, ∃ L, LipschitzOnWith L f (closedBall 0 R))
    (cχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) :
    ∃ K, LipschitzWith K (fun z => χ z*f z) := by
  obtain ⟨R,inside⟩ := hs.isCompact.isBounded.subset_closedBall (0:E)
  let S := closedBall (0:E) R
  obtain ⟨L,lf⟩ := loc R
  obtain ⟨K,lk⟩ := cχ.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  obtain ⟨C,cb⟩ := (isCompact_closedBall (0:E) R).bddAbove_image (cχ.continuous.norm.continuousOn)
  let A := max C 0*(L:ℝ)+B*K
  have b0 := (norm_nonneg (f 0)).trans (bf 0)
  have bK : B*K≤A := le_add_of_nonneg_left (mul_nonneg (le_max_right _ _) L.coe_nonneg)
  have ap : 0≤A := (mul_nonneg b0 K.coe_nonneg).trans bK
  refine ⟨⟨A,ap⟩,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  have bdχ (x : E) (hx : x∈S) : ‖χ x‖≤max C 0 := (cb ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  have outside (x : E) (hx : x∉S) : χ x=0 := by
    by_contra nz;exact hx (inside (subset_tsupport χ nz))
  have both (x y : E) (hx : x∈S) (hy : y∈S) : ‖χ x*f x-χ y*f y‖≤A*dist x y := by
    rw [show χ x*f x-χ y*f y=χ x*(f x-f y)+(χ x-χ y)*f y by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    have s : ‖f x-f y‖≤L*dist x y := lf.dist_le_mul x hx y hy
    have t : ‖χ x-χ y‖≤K*dist x y := lk.dist_le_mul x y
    have a := mul_le_mul (bdχ x hx) s (norm_nonneg _) (le_max_right _ _)
    have b := mul_le_mul t (bf y) (norm_nonneg _) (mul_nonneg K.coe_nonneg dist_nonneg)
    dsimp only [A];nlinarith only [a,b]
  have one (x y : E) (hy : y∉S) : ‖χ x*f x-χ y*f y‖≤A*dist x y := by
    have h := lk.dist_le_mul x y
    rw [outside y hy,dist_eq_norm,sub_zero] at h
    rw [outside y hy,zero_mul,sub_zero,norm_mul]
    exact (mul_le_mul h (bf x) (norm_nonneg _) (mul_nonneg K.coe_nonneg dist_nonneg)).trans
      (by calc (K:ℝ)*dist x y*B=B*K*dist x y := by ring
               _≤A*dist x y := mul_le_mul_of_nonneg_right bK dist_nonneg)
  intro x y
  change ‖χ x*f x-χ y*f y‖≤A*dist x y
  by_cases hy : y∈S
  · by_cases hx : x∈S
    · exact both x y hx hy
    · rw [norm_sub_rev,dist_comm];exact one y x hx
  · exact one x y hy

theorem differentiable_ae_local_channel (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (u : ℝ) (f : E→ℝ) (loc : ∀ R : ℝ,∃ L,LipschitzOnWith L f (closedBall 0 R)) :
    ∀ᵐ x ∂outputLaw π₀ u,DifferentiableAt ℝ f x := by
  rw [outputLaw_eq_withDensity]
  apply (withDensity_absolutelyContinuous volume _).ae_le
  have ae (n : ℕ) : ∀ᵐ x ∂(volume : Measure E), x∈closedBall (0:E) n →
      DifferentiableWithinAt ℝ f (closedBall 0 n) x := (loc n).choose_spec.ae_differentiableWithinAt_of_mem_of_real
  filter_upwards [ae_all_iff.mpr ae] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  have sub : x∈ball (0:E) n := by simpa using hn
  exact (hx n (ball_subset_closedBall sub)).differentiableAt (mem_of_superset (isOpen_ball.mem_nhds sub) ball_subset_closedBall)

end SqrtDiffusion.November.CorrectedDriver
