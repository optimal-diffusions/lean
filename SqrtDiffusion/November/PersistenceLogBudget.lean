import SqrtDiffusion.November.PersistenceScheduleBudgets
import SqrtDiffusion.November.PersistenceCalibratedRealWindow

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The polynomial snapshot budget is covered as soon as p ≥ 64 and
p ≥ 4 log n for an ambient dimension n bounding the intrinsic dimension. -/
theorem persistence_log_budget {n d p : ℝ} (hn : 0<n) (hd : 0≤d) (dim : d≤n)
    (hp : 64≤p) (hlog : 4*log n≤p) :
    log (60000000*(d+p)^2)≤p := by
  let x := exp (p/4)
  have x0 : 0<x := exp_pos _
  have dx : d≤x := dim.trans ((log_le_iff_le_exp hn).mp (by linarith only [hlog]))
  have px : p≤x := by
    have a := add_one_le_exp (p/8)
    have square := pow_le_pow_left₀ (by linarith only [hp] : 0≤p/8+1) a 2
    rw [show x=exp (p/8)^2 by dsimp [x];rw [sq,←exp_add];congr 1;ring]
    nlinarith only [square,mul_nonneg (by linarith only [hp] : 0≤p) (sub_nonneg.mpr hp)]
  have y : 240000000≤exp (p/2) := by
    have bound := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) exp_one_gt_two.le 32
    have e : exp (32:ℝ)=exp 1^32 := by simp [←exp_nat_mul]
    rw [←e] at bound
    exact (le_trans (by norm_num : (240000000:ℝ)≤2^32) bound).trans (exp_le_exp.mpr (by linarith))
  have pos : 0<60000000*(d+p)^2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  apply (log_le_iff_le_exp pos).mpr
  calc
    _ ≤ 60000000*(2*x)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith only [dx,px]) 2) (by norm_num)
    _ = 240000000*exp (p/2) := by dsimp [x];rw [mul_pow,sq (exp _),←exp_add,show p/4+p/4=p/2 by ring];ring
    _ ≤ exp (p/2)*exp (p/2) := mul_le_mul_of_nonneg_right y (exp_pos _).le
    _ = _ := by rw [←exp_add];congr 1;ring

end SqrtDiffusion.November
