import SqrtDiffusion.Diffusion.BrownianLevelPath

/-! # Exact dyadic grid and original-level interpolation values -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open Set

def gridPoint (m r : ℕ) : ℝ := (r:ℝ)/(2:ℝ)^m

theorem gridPoint_nonneg (m r : ℕ) : 0 ≤ gridPoint m r := by unfold gridPoint; positivity

theorem gridPoint_le_one {m r : ℕ} (hr : r ≤ 2^m) : gridPoint m r ≤ 1 := by
  rw [gridPoint,div_le_one (by positivity : (0:ℝ) < 2^m)]
  exact_mod_cast hr

def gridTime (m : ℕ) (r : Fin (2^m+1)) : Icc (0:ℝ) 1 :=
  ⟨gridPoint m r.val,gridPoint_nonneg m r.val,gridPoint_le_one (by omega)⟩

theorem gridPoint_even (m r : ℕ) : gridPoint (m+1) (2*r) = gridPoint m r := by
  unfold gridPoint
  push_cast
  rw [pow_succ]
  field_simp

theorem levelTent_gridPoint {m n : ℕ} (hmn : m ≤ n) (j r : ℕ) :
    levelTent n j (gridPoint m r) = 0 := by
  have hpow : (2:ℝ)^n = (2:ℝ)^m*(2:ℝ)^(n-m) := by
    rw [← pow_add,show m+(n-m)=n by omega]
  have hscale : (2:ℝ)^n*gridPoint m r = ((2^(n-m)*r:ℕ):ℝ) := by
    rw [gridPoint,hpow]
    push_cast
    field_simp
  rw [levelTent,hscale]
  exact tent_natCast j _

theorem levelTent_gridMidpoint (n j k : ℕ) :
    levelTent n j (gridPoint (n+1) (2*k+1)) = if j=k then 1 else 0 := by
  have hscale : (2:ℝ)^n*gridPoint (n+1) (2*k+1) = (k:ℝ)+1/2 := by
    unfold gridPoint
    push_cast
    rw [pow_succ]
    field_simp
  rw [levelTent,hscale]
  split_ifs with h
  · subst j; exact tent_midpoint k
  · exact tent_other_midpoint h

theorem levelPath_gridTime {m n : ℕ} (hmn : m ≤ n) (ω : Seed) (r : Fin (2^m+1)) :
    levelPath n ω (gridTime m r) = 0 := by
  simp only [levelPath_apply,gridTime,levelTent_gridPoint hmn,mul_zero,Finset.sum_const_zero]

theorem levelPath_gridMidpoint (n : ℕ) (ω : Seed) (j : Fin (2^n)) :
    levelPath n ω (gridTime (n+1) ⟨2*j.val+1,by
      rw [pow_succ]
      omega⟩) = amplitude n*ω (2^n+j.val) := by
  classical
  rw [levelPath_apply]
  congr 1
  simp only [gridTime,levelTent_gridMidpoint]
  have he : ∀ k : Fin (2^n), (k.val=j.val) ↔ k=j := fun k => Fin.ext_iff.symm
  simp only [he]
  simp

end SqrtDiffusion.Diffusion.Brownian
