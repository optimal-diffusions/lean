import SqrtDiffusion.November.CorrectedDriverTaylor

set_option warningAsError true
open MeasureTheory Real Set Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
open scoped InnerProductSpace ContDiff
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

/-- All non-Gaussian errors in the reversed Euler cell have a uniform
parabolic third-order bound on each compact spacetime cylinder. -/
theorem local_detailed_balance (h₂ : MemLp id 2 π₀) (a b R : ℝ) {η : ℝ} (hη : 0<η) :
    ∃ K : ℝ, 0≤K ∧ ∀ u h : ℝ, 0<h → a≤u → u+h≤b → ∀ x∈closedBall (0:E) R,
      ∀ y∈closedBall (0:E) R,
      let d := y-x
      let C := posteriorCovariance π₀ u x
      |log (cellRatio π₀ η u h x y)-(h*operatorTrace C-⟪d,C d⟫_ℝ/(2*η))|
        ≤ K*(h^2+h*‖d‖+‖d‖^3) := by
  obtain ⟨A,hA,tA⟩ := time_density_taylor π₀ h₂ a b R
  obtain ⟨B,hB,tB⟩ := spatial_density_taylor π₀ h₂ a b R
  obtain ⟨L,hL,tL⟩ := persistence_cylinder_taylor π₀ h₂ a b R
  have compact : IsCompact (Icc a b ×ˢ closedBall (0:E) R) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have convex := (convex_Icc a b).prod (convex_closedBall (0:E) R)
  have m := contDiff_posteriorMean_joint π₀
  let beta := fun p : ℝ×E => backwardDrift π₀ η p.1 p.2
  have sb : ContDiff ℝ ∞ beta := m.neg.add ((contDiff_const (c:=η)).smul (m.sub contDiff_snd))
  obtain ⟨J,tJ⟩ := m.contDiffOn.exists_lipschitzOnWith (by simp) convex compact
  obtain ⟨N,tN⟩ := (sb.norm_sq (𝕜:=ℝ)).contDiffOn.exists_lipschitzOnWith (by simp) convex compact
  let V := |1/2-1/(2*η)|
  let K := A+B+V*((J:ℝ)+L)+(N:ℝ)/(4*η)
  have e4 : 0<4*η := by positivity
  have vpos : 0≤V := abs_nonneg _
  refine ⟨K,by dsimp only [K];positivity,?_⟩
  intro u h hh hu hb x hx y hy d C
  have hu' : u∈Icc a b := ⟨hu,by linarith⟩
  have uv : u+h∈Icc a b := ⟨by linarith,hb⟩
  let T := log (normalizer π₀ (u+h) y)-log (normalizer π₀ u y)-h*logTimeSlope π₀ u x
  let S := log (normalizer π₀ u y)-log (normalizer π₀ u x)-⟪channelScore π₀ u x,d⟫_ℝ-⟪C d-d,d⟫_ℝ/2
  let H := posteriorMean π₀ (u+h) y-posteriorMean π₀ u x-C d
  let U := ‖backwardDrift π₀ η (u+h) y‖^2-‖backwardDrift π₀ η u x‖^2
  have bt : |T|≤A*(h+‖d‖)*h := tA u h hh.le hu hb x hx y hy
  have bs : |S|≤B*‖d‖^3 := tB u hu' x hx y hy
  have bj := tJ.dist_le_mul (x:=(u+h,y)) (y:=(u,y)) ⟨uv,hy⟩ ⟨hu',hy⟩
  have bj' : ‖posteriorMean π₀ (u+h) y-posteriorMean π₀ u y‖≤(J:ℝ)*h := by
    simpa [Prod.dist_eq,Real.dist_eq,dist_eq_norm,abs_of_pos hh,max_eq_left hh.le] using bj
  have bh : ‖H‖≤(J:ℝ)*h+L*‖d‖^2 := by
    have eq : H = (posteriorMean π₀ (u+h) y-posteriorMean π₀ u y)+
       (posteriorMean π₀ u y-posteriorMean π₀ u x-C d) := by dsimp only [H];abel
    rw [eq];exact (norm_add_le _ _).trans (add_le_add bj' (tL u hu' x hx y hy))
  have bn := tN.dist_le_mul (x:=(u+h,y)) (y:=(u,x)) ⟨uv,hy⟩ ⟨hu',hx⟩
  have bu : |U|≤(N:ℝ)*(h+‖d‖) := by
    change |U|≤(N:ℝ)*dist (u+h,y) (u,x) at bn
    apply bn.trans (mul_le_mul_of_nonneg_left _ N.2)
    rw [Prod.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos hh,dist_eq_norm]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left hh.le)
  let Q := h*operatorTrace C-⟪d,C d⟫_ℝ/(2*η)
  have hq := cell_log_ratio_decomposition π₀ h₂ hη hh u x y
  dsimp only at hq
  rw [(hasDerivAt_log_normalizer_time π₀ h₂ u x).deriv] at hq
  have I : ⟪d,channelScore π₀ (u+h) y⟫_ℝ =
    ⟪d,channelScore π₀ u x⟫_ℝ + ⟪d,C d-d⟫_ℝ + ⟪d,H⟫_ℝ := by
    rw [←inner_add_right,←inner_add_right]
    congr 1
    dsimp [channelScore,H,d];abel
  have hs0 := real_inner_comm (channelScore π₀ u x) d
  have hs1 := real_inner_comm (C d-d) d
  have eq : log (cellRatio π₀ η u h x y)-Q =
      -T-S+(1/2-1/(2*η))*⟪d,H⟫_ℝ+h*U/(4*η) := by
    rw [hq]
    dsimp only [T,S,Q,U,logTimeSlope]
    simp only [inner_add_right] at *
    dsimp only [d,C,H] at I hs0 hs1 ⊢
    linear_combination (norm := ring) I / 2 + hs0 + hs1 / 2
  change |log (cellRatio π₀ η u h x y)-Q|≤_
  rw [eq]
  have bi : |(1/2-1/(2*η))*⟪d,H⟫_ℝ|≤V*(‖d‖*((J:ℝ)*h+L*‖d‖^2)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm d H).trans
      (mul_le_mul_of_nonneg_left bh (norm_nonneg _))) vpos
  have bb : |h*U/(4*η)|≤h*((N:ℝ)*(h+‖d‖))/(4*η) := by
    rw [abs_div,abs_mul,abs_of_pos e4,abs_of_pos hh];gcongr
  have absSum : |-T-S+(1/2-1/(2*η))*⟪d,H⟫_ℝ+h*U/(4*η)|≤
      |T|+|S|+|(1/2-1/(2*η))*⟪d,H⟫_ℝ|+|h*U/(4*η)| := by
    apply (abs_add_le ..).trans;gcongr
    apply (abs_add_le ..).trans;gcongr
    simpa only [sub_eq_add_neg,abs_neg] using (abs_add_le (-T) (-S))
  apply absSum.trans ((add_le_add (add_le_add (add_le_add bt bs) bi) bb).trans _)
  have den := div_nonneg N.2 e4.le
  let e := ‖d‖
  have eh : 0≤e := norm_nonneg _
  have hj := J.2
  let Z := h^2+h*e+e^3
  have h0 : h^2+h*e≤Z := le_add_of_nonneg_right (by positivity)
  have h1 : e^3≤Z := le_add_of_nonneg_left (by positivity)
  have h2 : h*e≤Z := by dsimp [Z];linarith [sq_nonneg h,pow_nonneg eh 3]
  calc
    _ = A*(h^2+h*e) + B*e^3 + V*((J:ℝ)*(h*e)+L*e^3) + ((N:ℝ)/(4*η))*(h^2+h*e) := by dsimp [e];ring
    _ ≤ A*Z+B*Z+V*((J:ℝ)*Z+L*Z)+((N:ℝ)/(4*η))*Z := by gcongr
    _ = _ := by dsimp only [K,Z,e];ring

end SqrtDiffusion.November.CorrectedDriver
