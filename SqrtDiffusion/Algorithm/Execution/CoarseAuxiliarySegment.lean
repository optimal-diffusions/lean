import SqrtDiffusion.Algorithm.Execution.CoarseInjectivitySuppliers
import SqrtDiffusion.Algorithm.Execution.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Parameters.CoarseAuxiliaryCollisionBudget

/-! # Literal equal-time auxiliary segments and old-prefix displacement
These are the actual source perturbations, with the original scale used once. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)

/-- The literal segment from the Euler look-ahead point to an original auxiliary point. -/
def coarseAuxiliarySegment (k : Fin J × HullIndex J) (θ : ℝ) (x : EuclideanSpace ℝ ι) :=
  eulerMap prior s (3*h) x+θ • coarseAuxPerturbation prior hJ s h Cstar k x

@[simp] theorem coarseAuxiliarySegment_zero (k : Fin J × HullIndex J) (x : EuclideanSpace ℝ ι) :
    coarseAuxiliarySegment prior hJ s h Cstar k 0 x=eulerMap prior s (3*h) x := by
  simp [coarseAuxiliarySegment]

@[simp] theorem coarseAuxiliarySegment_one (k : Fin J × HullIndex J) (x : EuclideanSpace ℝ ι) :
    coarseAuxiliarySegment prior hJ s h Cstar k 1 x=coarsePotentialPoint hJ prior s h Cstar x k := by
  simp only [coarseAuxiliarySegment,one_smul,← coarsePotentialPoint_eq_euler_add]

variable {H : Type*} (eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Current old row included: k0<=m, not only completed earlier auxiliary rows. -/
theorem coarseAuxPerturbation_prefix_norm (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J) :
    ‖coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w)‖≤coarseTrajectoryDelta J b h L Cstar := by
  have ht := coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k0.val hk0
  have hd := coarsePotentialPoint_displacement_le prior hJ s h (z w) Cstar b d1 L p h3 hC k0.val ht k0 rfl a
  have he : channelPosteriorPairDisplacement prior s (s+3*h) (z w)
      (coarsePotentialPoint hJ prior s h Cstar (z w) (k0,a))=
      coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w) := by
    unfold channelPosteriorPairDisplacement coarseAuxPerturbation eulerMap
    rw [add_sub_cancel_left]
    abel
  rwa [he] at hd

/-- Segment scaling is retained explicitly, including the Euler endpoint θ=0. -/
theorem coarseAuxPerturbation_prefix_smul_norm (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m)
    (a : HullIndex J) {θ : ℝ} (hθ : 0≤θ) :
    ‖θ • coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w)‖≤θ*coarseTrajectoryDelta J b h L Cstar := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ]
  exact mul_le_mul_of_nonneg_left (coarseAuxPerturbation_prefix_norm prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a) hθ

end SqrtDiffusion.Algorithm.Execution
