import SqrtDiffusion.November.PersistenceScheduledJacobianCap

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector
/-- The reciprocal coarse step and number of binary levels on the original
rounded grid. These are inferred from the actual ceiling and floor. -/
theorem persistence_grid_work_geometry {U d1 ch p η : ℝ}
    (up : 0<U) (dim : 1≤d1) (chp : 0<ch) (hp : 1≤p) (he : η≤1)
    (base : 4*(ch/(4*p))≤U*d1) (confidence : log (60000000*d1^2)≤p) :
    let σ := ch/(4*p)
    let N := ⌈U*d1/(4*σ)⌉₊
    let hf := U/N
    let m := max (η*d1) (sqrt d1)
    let J := ⌊logb 2 (4*σ/(hf*m))⌋₊
    0<step hf J ∧ 1/step hf J≤(2/ch)*p*m ∧ 1+(J:ℝ)≤2*p := by
  intro σ N hf m J
  have pp : 0<p := by linarith
  have sp : 0<σ := div_pos chp (by positivity)
  obtain ⟨fp,_,_,_,fine⟩ := persistence_rounded_budgets up dim sp he base
  change 0<hf at fp
  change 4*σ/hf≤2*d1 at fine
  have m1 : 1≤m := (one_le_sqrt.mpr dim).trans (le_max_right _ _)
  have mp : 0<m := by linarith
  have stepP := step_pos fp J
  let x := 4*σ/(hf*m)
  have xp : 0<x := div_pos (by positivity) (mul_pos fp mp)
  have flo : logb 2 x<(J:ℝ)+1 := Nat.lt_floor_add_one _
  have pow := (logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<2) xp).mp flo
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_one] at pow
  have dy := (div_lt_iff₀ (mul_pos fp mp)).mp pow
  change 4*σ<2^J*2*(hf*m) at dy
  have coarse : 4*σ≤2*(step hf J)*m := dy.le.trans_eq (by simp only [step,cells,Nat.cast_pow,Nat.cast_ofNat];ring)
  have cs : ch≤2*(step hf J)*m*p := by
    have eq : 4*σ=ch/p := by dsimp [σ];ring
    exact (div_le_iff₀ pp).mp (eq ▸ coarse)
  have reciprocal : 1/step hf J≤(2/ch)*p*m := by
    apply (div_le_iff₀ stepP).mpr
    field_simp [chp.ne']
    nlinarith only [cs]
  have baseX : x≤2*d1 := by
    have h : x=(4*σ/hf)/m := by dsimp only [x];ring
    rw [h]
    exact (div_le_self (by positivity) m1).trans fine
  have logPos := log_pos (by norm_num : (1:ℝ)<2)
  have conf' : 2*log (2*d1)≤p := by
    have dp : 0<d1 := by linarith
    have le : (2*d1)^2≤60000000*d1^2 := by nlinarith only [sq_nonneg d1]
    have l := log_le_log (sq_pos_of_pos (by positivity)) le
    rw [log_pow] at l
    exact l.trans confidence
  have jbound : (J:ℝ)≤p := by
    by_cases small : x<1
    · have neg := logb_neg (by norm_num : (1:ℝ)<2) xp small
      have z : J=0 := Nat.floor_eq_zero.mpr (by linarith only [neg])
      rw [z,Nat.cast_zero];linarith
    · have fj : (J:ℝ)≤logb 2 x := Nat.floor_le (logb_nonneg (by norm_num) (le_of_not_gt small))
      apply fj.trans
      rw [logb,div_le_iff₀ logPos]
      have l := log_le_log xp baseX
      have m := mul_le_mul_of_nonneg_left (by linarith only [log_two_gt_d9] : (1:ℝ)/2≤log 2) pp.le
      linarith only [conf',m,l]
  exact ⟨stepP,reciprocal,by linarith⟩

end SqrtDiffusion.November
