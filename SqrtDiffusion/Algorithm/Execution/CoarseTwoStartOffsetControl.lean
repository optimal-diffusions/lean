import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartOffsetData

/-! # Source-paid normalization of the actual combined Euler-offset likelihood -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The existing scalar source guard is monotone in the actual offset modulus. -/
theorem coarseTwoStart_offset_norm_guards {b d1 h L Cstar : ℝ}
    (p : CoarseTrajectoryScale J b d1 h L Cstar) {c : ℂ} (hc : ‖c‖≤34*h^2) :
    8*‖c‖*coarseTwoStartOffsetBudget J d1≤1/160 ∧
      32*(‖c‖*coarseTwoStartOffsetBudget J d1/(1/160))≤1/2 := by
  have hD : 0≤coarseTwoStartOffsetBudget J d1 := le_trans (by norm_num) p.two_start_offset_budget_one
  have hg := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤64)) hD).trans p.two_start_offset_partition_guard
  constructor <;> nlinarith [mul_nonneg (norm_nonneg c) hD]

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : Bool → H) (m : ℕ)
variable (hg : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w false))=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w true)))
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (26/25))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam hu

theorem coarseTwoStart_offset_partition_control (hp : MemLp id 2 prior) :
    Integrable (coarseTwoStartOffsetWeight prior hJ s h Cstar (fun j => z (w j)) n q lam u)
      (Channel.posterior prior s (z (w false))) ∧
      ‖coarseTwoStartOffsetPartition prior hJ s h Cstar (fun j => z (w j)) n q lam u-1‖≤
        32*(‖hullEulerOffset s h u‖*coarseTwoStartOffsetBudget J d1/(1/160)) ∧
      1/2≤‖coarseTwoStartOffsetPartition prior hJ s h Cstar (fun j => z (w j)) n q lam u‖ := by
  have hd := coarseTwoStart_hull_absolute_domination prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu
  have ht := coarseTwoStart_offset_tiltedMoments prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam u hp
  have hc := coarseTwoStart_offset_norm_guards p
    (coarseTwoStart_offset_scalar_bound hJ s h Cstar p.step_pos h3 hC q hu)
  have h1 := (coarseTwoStartHull_density_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2.1
  unfold coarseTwoStartOffsetPartition coarseTwoStartOffsetWeight
  simpa only [show (16:ℝ)*2=32 by norm_num] using absolute_tilted_partition_control hd ht hc.1 (by simpa only [show (16:ℝ)*2=32 by norm_num] using hc.2) h1

theorem coarseTwoStart_offset_normalized (hp : MemLp id 2 prior) :
    coarseTwoStartOffsetPartition prior hJ s h Cstar (fun j => z (w j)) n q lam u≠0 ∧
      Integrable (coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u)
        (Channel.posterior prior s (z (w false))) ∧
      (∫ y, coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u y
        ∂Channel.posterior prior s (z (w false)))=1 := by
  have hc := coarseTwoStart_offset_partition_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu hp
  have hnz : coarseTwoStartOffsetPartition prior hJ s h Cstar (fun j => z (w j)) n q lam u≠0 := by
    intro hz
    have hh := hc.2.2
    rw [hz,norm_zero] at hh
    norm_num at hh
  exact ⟨hnz,integrable_normalizedDensity hc.1,integral_normalizedDensity hnz⟩

theorem coarseTwoStart_offset_exp_moment (hp : MemLp id 2 prior) {eta : ℝ}
    (heta : eta+‖hullEulerOffset s h u‖≤1/160) :
    Integrable (fun y => ‖coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u y‖*
      Real.exp (eta*coarseTwoStartStatistic prior s (fun j => z (w j)) lam y))
      (Channel.posterior prior s (z (w false))) ∧
    (∫ y, ‖coarseTwoStartOffsetDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u y‖*
      Real.exp (eta*coarseTwoStartStatistic prior s (fun j => z (w j)) lam y)
      ∂Channel.posterior prior s (z (w false)))≤4*Real.exp (coarseTwoStartOffsetBudget J d1) := by
  have hd := coarseTwoStart_hull_absolute_domination prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu
  have ht := coarseTwoStart_offset_tiltedMoments prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn lam hlam u hp
  have hc := coarseTwoStart_offset_norm_guards p
    (coarseTwoStart_offset_scalar_bound hJ s h Cstar p.step_pos h3 hC q hu)
  have h1 := (coarseTwoStartHull_density_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu).2.2.1
  unfold coarseTwoStartOffsetDensity coarseTwoStartOffsetWeight
  simpa only [show (2:ℝ)*2=4 by norm_num] using absolute_tilted_exp_moment hd ht hc.1 (by simpa only [show (16:ℝ)*2=32 by norm_num] using hc.2) h1 heta

end SqrtDiffusion.Algorithm.Execution
