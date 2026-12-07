import SqrtDiffusion.Parameters.CoarseTrajectoryScale

/-! # Quantitative scalar budgets from the source calibration -/
noncomputable section
namespace SqrtDiffusion.Parameters
open Posterior

def coarseTrajectoryQ (J : ℕ) (b : ℝ) : ℝ := 16*(J:ℝ)^3/b

def coarseTrajectoryDelta (J : ℕ) (b h L Cstar : ℝ) : ℝ :=
  coarseTrajectoryA*Cstar*(J:ℝ)^4*h*Real.sqrt (L/b)

def coarseTrajectoryDbar (J : ℕ) (b d1 h L Cstar : ℝ) : ℝ :=
  positiveTrajectoryBudget (12*L) (16*d1) (coarseTrajectoryQ J b)
    (coarseTrajectoryDelta J b h L Cstar)

theorem coarseTrajectoryB_terms {Cstar : ℝ} (hC : 0 ≤ Cstar) :
    16/trajKLThreshold ≤ coarseTrajectoryB Cstar ∧
    3*Real.sqrt 3*coarseTrajectoryA*Cstar ≤ coarseTrajectoryB Cstar ∧
    coarseTrajectoryA^2*Cstar^2 ≤ coarseTrajectoryB Cstar ∧
    7*coarseTrajectoryE^2 ≤ coarseTrajectoryB Cstar ∧
    100000000 ≤ coarseTrajectoryB Cstar ∧ 220 ≤ coarseTrajectoryB Cstar := by
  have hq := trajKLThreshold_pos
  have ha := coarseTrajectoryA_pos
  have h1 : 0 ≤ 16/trajKLThreshold := by positivity
  have h2 : 0 ≤ 3*Real.sqrt 3*coarseTrajectoryA*Cstar := by positivity
  have h3 : 0 ≤ coarseTrajectoryA^2*Cstar^2 := by positivity
  unfold coarseTrajectoryB coarseTrajectoryE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

namespace CoarseTrajectoryScale
variable {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
include p

theorem b_pos : 0 < b := lt_trans (by norm_num) p.large

theorem J_real : 2 ≤ (J:ℝ) := by exact_mod_cast p.nodes

theorem J_cube : 8 ≤ (J:ℝ)^3 := by
  have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) p.J_real 3
  norm_num at hx
  exact hx

theorem J_cube_le_b : (J:ℝ)^3 ≤ b := by
  have hB := coarseTrajectoryB_one_le p.auxiliary_nonneg
  have hm := mul_le_mul_of_nonneg_right hB (pow_nonneg (Nat.cast_nonneg J) 3)
  have he : (J:ℝ)^3 ≤ coarseTrajectoryB Cstar*(J:ℝ)^3 := by
    simpa only [one_mul] using hm
  exact he.trans p.budget

theorem J_le_b : (J:ℝ) ≤ b := by
  have hj : 1 ≤ (J:ℝ) := le_trans (by norm_num) p.J_real
  exact (le_self_pow₀ hj (by decide : (3:ℕ)≠0)).trans p.J_cube_le_b

theorem component_budget {K : ℝ} (hK : K ≤ coarseTrajectoryB Cstar) : K*(J:ℝ)^3 ≤ b :=
  (mul_le_mul_of_nonneg_right hK (pow_nonneg (Nat.cast_nonneg J) 3)).trans p.budget

theorem scaled_J_power {K : ℝ} (hKB : K ≤ coarseTrajectoryB Cstar) (n : ℕ) :
    K*(J:ℝ)^(3+n) ≤ b^(n+1) := by
  calc _ = (K*(J:ℝ)^3)*(J:ℝ)^n := by rw [pow_add]; ring
       _ ≤ b*b^n := mul_le_mul (p.component_budget hKB)
         (pow_le_pow_left₀ (Nat.cast_nonneg J) p.J_le_b n)
         (pow_nonneg (Nat.cast_nonneg J) n) p.b_pos.le
       _ = _ := by rw [pow_succ]; ring

theorem step_square_plain : h^2 ≤ 1/b^5 := by
  have he : h^2 ≤ h^2*d1 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left p.intrinsic (sq_nonneg h)
  exact he.trans p.step_square

theorem Q_pos : 0 < coarseTrajectoryQ J b := by
  have hj : 0 < (J:ℝ) := lt_of_lt_of_le (by norm_num) p.J_real
  have hb := p.b_pos
  unfold coarseTrajectoryQ
  positivity

theorem Q_le_threshold : coarseTrajectoryQ J b ≤ trajKLThreshold := by
  have ht := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).1
  have hq := trajKLThreshold_pos
  unfold coarseTrajectoryQ
  apply (div_le_iff₀ p.b_pos).mpr
  have hmul := (div_le_iff₀ hq).mp (show 16*(J:ℝ)^3/trajKLThreshold ≤ b by
    simpa only [div_mul_eq_mul_div] using ht)
  nlinarith

theorem delta_nonneg : 0 ≤ coarseTrajectoryDelta J b h L Cstar := by
  have ha := coarseTrajectoryA_pos
  have hC := p.auxiliary_nonneg
  have hh := p.step_pos
  unfold coarseTrajectoryDelta
  positivity
end CoarseTrajectoryScale
end SqrtDiffusion.Parameters
