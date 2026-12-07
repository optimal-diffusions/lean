import SqrtDiffusion.Diffusion.BrownianDyadicGrid

/-! # Affine behavior of old tents on a refined dyadic cell -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian

private theorem hat_relu (z : ℝ) :
    max 0 (1-|z|) = max 0 (z+1)-2*max 0 z+max 0 (z-1) := by
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz]
    simp only [max_def]
    split_ifs <;> linarith
  · rw [abs_of_nonpos (le_of_not_ge hz)]
    simp only [max_def]
    split_ifs <;> linarith

theorem tent_relu (j : ℕ) (x : ℝ) :
    tent j x = max 0 (2*x-2*(j:ℝ))-2*max 0 (2*x-(2*(j:ℝ)+1))+
      max 0 (2*x-(2*(j:ℝ)+2)) := by
  have h := hat_relu (2*x-(2*(j:ℝ)+1))
  rw [show 2*x-(2*(j:ℝ)+1)+1 = 2*x-2*(j:ℝ) by ring,
    show 2*x-(2*(j:ℝ)+1)-1 = 2*x-(2*(j:ℝ)+2) by ring] at h
  exact h

private theorem relu_div (x : ℝ) {q : ℝ} (hq : 0 < q) :
    max 0 (x/q) = max 0 x / q := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx,max_eq_right (div_nonneg hx hq.le)]
  · rw [max_eq_left (le_of_not_ge hx),max_eq_left
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) hq.le),zero_div]

private theorem relu_grid_midpoint (k r : ℕ) :
    max 0 ((r:ℝ)+1/2-(k:ℝ)) =
      (max 0 ((r:ℝ)-(k:ℝ))+max 0 ((r:ℝ)+1-(k:ℝ)))/2 := by
  by_cases h : k ≤ r
  · have hr : (k:ℝ) ≤ r := by exact_mod_cast h
    rw [max_eq_right (by linarith : (0:ℝ) ≤ r+1/2-k),
      max_eq_right (sub_nonneg.mpr hr),max_eq_right (by linarith : (0:ℝ) ≤ r+1-k)]
    ring
  · have hr : (r:ℝ)+1 ≤ k := by exact_mod_cast (show r+1 ≤ k by omega)
    rw [max_eq_left (by linarith : (r:ℝ)+1/2-k ≤ 0),
      max_eq_left (by linarith : (r:ℝ)-k ≤ 0),max_eq_left (by linarith : (r:ℝ)+1-k ≤ 0)]
    norm_num

private theorem tent_scaled_repr (j q : ℕ) (hq : 0 < q) (x : ℝ) :
    tent j (x/(2*(q:ℝ))) =
      (max 0 (x-((2*q*j:ℕ):ℝ))-2*max 0 (x-((q*(2*j+1):ℕ):ℝ))+
        max 0 (x-((2*q*(j+1):ℕ):ℝ)))/(q:ℝ) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  rw [tent_relu]
  have h1 : 2*(x/(2*(q:ℝ)))-2*(j:ℝ) = (x-((2*q*j:ℕ):ℝ))/(q:ℝ) := by
    push_cast
    field_simp
  have h2 : 2*(x/(2*(q:ℝ)))-(2*(j:ℝ)+1) =
      (x-((q*(2*j+1):ℕ):ℝ))/(q:ℝ) := by
    push_cast
    field_simp
  have h3 : 2*(x/(2*(q:ℝ)))-(2*(j:ℝ)+2) =
      (x-((2*q*(j+1):ℕ):ℝ))/(q:ℝ) := by
    push_cast
    field_simp
  rw [h1,h2,h3,relu_div _ hqr,relu_div _ hqr,relu_div _ hqr]
  ring

theorem tent_refined_midpoint (j q r : ℕ) (hq : 0 < q) :
    tent j (((r:ℝ)+1/2)/(2*(q:ℝ))) =
      (tent j ((r:ℝ)/(2*(q:ℝ)))+tent j (((r:ℝ)+1)/(2*(q:ℝ))))/2 := by
  rw [tent_scaled_repr j q hq,tent_scaled_repr j q hq,tent_scaled_repr j q hq]
  rw [relu_grid_midpoint, relu_grid_midpoint, relu_grid_midpoint]
  ring

theorem levelTent_old_midpoint {n m : ℕ} (hnm : n < m) (j r : ℕ) :
    levelTent n j (gridPoint (m+1) (2*r+1)) =
      (levelTent n j (gridPoint m r)+levelTent n j (gridPoint m (r+1)))/2 := by
  let q : ℕ := 2^(m-n-1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hp : (2:ℝ)^m = (2:ℝ)^n*(2*(q:ℝ)) := by
    have hi : m = n+(m-n-1)+1 := by omega
    calc
      _ = (2:ℝ)^(n+(m-n-1)+1) := congrArg (fun k => (2:ℝ)^k) hi
      _ = _ := by simp only [pow_add,pow_one,q,Nat.cast_pow,Nat.cast_ofNat]; ring
  have h1 : (2:ℝ)^n*gridPoint m r = (r:ℝ)/(2*(q:ℝ)) := by
    rw [gridPoint,hp]
    field_simp
  have h2 : (2:ℝ)^n*gridPoint m (r+1) = ((r:ℝ)+1)/(2*(q:ℝ)) := by
    rw [gridPoint,hp]
    push_cast
    field_simp
  have h3 : (2:ℝ)^n*gridPoint (m+1) (2*r+1) = ((r:ℝ)+1/2)/(2*(q:ℝ)) := by
    rw [gridPoint,pow_succ,hp]
    push_cast
    field_simp
  simp only [levelTent,h1,h2,h3]
  exact tent_refined_midpoint j q r hq

end SqrtDiffusion.Diffusion.Brownian
