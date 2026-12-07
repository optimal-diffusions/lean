import SqrtDiffusion.November.VisitCapCombinedReserves
import Mathlib.Analysis.Complex.ExponentialBounds

set_option warningAsError true
open Real Set
noncomputable section
namespace SqrtDiffusion.November

open SqrtDiffusion.Algorithm.UniformDyadicSelector
/-- The compact-cylinder proof constants, with an explicit sufficient upper
bound for the original absolute mesh constant and an integer analysis cutoff. -/
theorem persistence_absolute_budgets {ch A : ℝ} (_hc : 0<ch)
    (tiny : ch≤(1/16200000:ℝ)^2) (large : 4000000≤A) :
    ch≤1/(1024*(4:ℝ)^2) ∧ 72*ch*16777216≤1 ∧
    16*(162*100000*sqrt ch+6*1)≤(128:ℝ) ∧ 3*ch*128^2≤2 ∧
    3*sqrt (2*(exp 1*2^2+16/(1/4096:ℝ)^2))≤100000 ∧
    8*exp 3*(exp 1*2^2+16/(1/4096:ℝ)^2)≤(A/16)^2 := by
  have rt : sqrt ch≤1/16200000 := (sqrt_le_iff).mpr ⟨by norm_num,tiny⟩
  have e1 := exp_one_lt_three.le
  have e3 : exp (3:ℝ)≤27 := by
    have h := pow_le_pow_left₀ (exp_pos 1).le e1 3
    rw [show (3:ℝ)=1+1+1 by norm_num,exp_add,exp_add]
    nlinarith only [h]
  have val : 2*(exp 1*2^2+16/(1/4096:ℝ)^2)≤(30000:ℝ)^2 := by linarith only [e1]
  have root := (sqrt_le_iff).mpr (And.intro (by norm_num : (0:ℝ)≤30000) val)
  have bound := mul_le_mul e3 (show exp 1*2^2+16/(1/4096:ℝ)^2≤3*2^2+16/(1/4096:ℝ)^2 by linarith only [e1])
    (by positivity) (by norm_num)
  have minus : (4000000/16:ℝ)^2 ≤ (A/16)^2 := pow_le_pow_left₀ (by norm_num) (by linarith only [large]) 2
  refine ⟨by linarith only [tiny],by linarith only [tiny],by linarith only [rt],
    by linarith only [tiny],by linarith only [root],by nlinarith only [bound,minus]⟩

/-- Both ends of the November threshold interval follow from its actual
ceiling/floor grid. No bound on an arbitrary dyadic trace is supplied. -/
theorem persistence_rounded_budgets {U d1 σ η : ℝ} (hU : 0<U) (hd : 1≤d1)
    (hs : 0<σ) (he : η≤1) (base : 4*σ≤U*d1) :
    let N := ⌈U*d1/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*d1) (sqrt d1)))⌋₊
    0<hf ∧ (N:ℝ)*hf=U ∧ η*d1≤4*σ/step hf J ∧ sqrt d1≤4*σ/step hf J ∧ 4*σ/hf≤2*d1 := by
  intro N hf J
  obtain ⟨fp,cp,coarse⟩ := visit_schedule_coarse_upper hU hd hs he
  have dpos : 0<d1 := by linarith
  let m := max (η*d1) (sqrt d1)
  have mp : 0<m := (sqrt_pos.mpr dpos).trans_le (le_max_right _ _)
  have cm : m≤4*σ/step hf J := (le_div_iff₀ cp).mpr (by simpa only [mul_comm] using (le_div_iff₀ mp).mp coarse)
  let X := U*d1/(4*σ)
  have xp : 0<X := by dsimp [X];positivity
  have npos : 0<(N:ℝ) := xp.trans_le (Nat.le_ceil X)
  have big : 1≤X := (one_le_div (by positivity)).mpr base
  have nup : (N:ℝ)≤2*X := by linarith only [Nat.ceil_lt_add_one xp.le,big]
  have lh : (N:ℝ)*hf=U := by dsimp only [hf];field_simp
  refine ⟨fp,lh,(le_max_left _ _).trans cm,(le_max_right _ _).trans cm,?_⟩
  apply (div_le_iff₀ fp).mpr
  change 4*σ≤2*d1*(U/(N:ℝ))
  rw [←mul_div_assoc,le_div_iff₀ npos]
  have b := mul_le_mul_of_nonneg_left nup (by positivity : 0≤4*σ)
  calc
    _ ≤ _ := b
    _ = _ := by dsimp only [X];field_simp

end SqrtDiffusion.November
