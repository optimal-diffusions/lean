import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryGoodPrefix

/-! # KL sums retain every original auxiliary position, including duplicate points -/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Parameters
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem hullIndex_card (J : ℕ) : Fintype.card (HullIndex J) = 2*J^2 := by
  simp only [HullIndex, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem hullPosteriorKL_sum_le (J : ℕ) (s u rate : ℝ) (z : EuclideanSpace ℝ ι)
    (x : HullIndex J → EuclideanSpace ℝ ι) (hrate : 0≤rate)
    (hx : ∀ a, klDiv (Channel.posterior prior s z) (Channel.posterior prior u (x a)) ≤ ENNReal.ofReal rate) :
    (∑ a : HullIndex J, klDiv (Channel.posterior prior s z) (Channel.posterior prior u (x a))) ≤
      ENNReal.ofReal (2*(J:ℝ)^2*rate) := by
  calc _ ≤ ∑ _a : HullIndex J, ENNReal.ofReal rate := Finset.sum_le_sum (fun a _ => hx a)
       _ = ENNReal.ofReal (∑ _a : HullIndex J, rate) :=
         (ENNReal.ofReal_sum_of_nonneg (fun _ _ => hrate)).symm
       _ = _ := by
         congr 1
         simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hullIndex_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]

end SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem latest_family_budget : 2*(J:ℝ)^2*(4/b) ≤ coarseTrajectoryQ J b := by
  have hb := p.b_pos
  have hj := mul_le_mul_of_nonneg_right p.J_real (sq_nonneg (J:ℝ))
  unfold coarseTrajectoryQ
  calc _ = 8*(J:ℝ)^2/b := by ring
       _ ≤ 16*(J:ℝ)^3/b := div_le_div_of_nonneg_right (by nlinarith) hb.le

theorem euler_family_budget : 2*(J:ℝ)^2*(2/b) ≤ coarseTrajectoryQ J b := by
  have hb := p.b_pos
  have hnon : 0≤(J:ℝ)^2/b := by positivity
  have hm : 2*(J:ℝ)^2*(2/b) ≤ 2*(J:ℝ)^2*(4/b) := by
    rw [show 2*(J:ℝ)^2*(2/b) = 4*((J:ℝ)^2/b) by ring,
      show 2*(J:ℝ)^2*(4/b) = 8*((J:ℝ)^2/b) by ring]
    nlinarith
  exact hm.trans p.latest_family_budget

theorem full_prefix_budget (m : ℕ) (hm : m≤J) :
    (2+8*(m:ℝ)*(J:ℝ)^2)/b ≤ coarseTrajectoryQ J b := by
  have hb := p.b_pos
  have hm' : (m:ℝ)≤(J:ℝ) := by exact_mod_cast hm
  have hp := mul_le_mul_of_nonneg_right hm' (sq_nonneg (J:ℝ))
  have hj := p.J_cube
  unfold coarseTrajectoryQ
  exact div_le_div_of_nonneg_right (by nlinarith) hb.le
end SqrtDiffusion.Parameters.CoarseTrajectoryScale
