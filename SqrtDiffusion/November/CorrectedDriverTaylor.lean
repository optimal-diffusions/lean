import SqrtDiffusion.November.CorrectedDriverCell
import SqrtDiffusion.November.PersistenceFlowTaylor

set_option warningAsError true
open MeasureTheory Real Set Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
open scoped InnerProductSpace ContDiff
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

/-- Uniform cubic error for the physical channel log density on a compact
cylinder, using only the prior's second moment. -/
theorem spatial_density_taylor (h₂ : MemLp id 2 π₀) (a b R : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ u∈Icc a b, ∀ x∈closedBall (0:E) R, ∀ y∈closedBall (0:E) R,
      let d := y-x
      |log (normalizer π₀ u y)-log (normalizer π₀ u x)-⟪channelScore π₀ u x,d⟫_ℝ-
        ⟪posteriorCovariance π₀ u x d-d,d⟫_ℝ/2| ≤ K*‖d‖^3 := by
  obtain ⟨K,kpos,km⟩ := persistence_cylinder_taylor π₀ h₂ a b R
  refine ⟨K,kpos,?_⟩
  intro u hu x hx y hy d
  let X := fun r : ℝ => x+r • d
  let C := posteriorCovariance π₀ u x
  let l := fun r => log (normalizer π₀ u (X r))
  let A := ⟪channelScore π₀ u x,d⟫_ℝ
  let B := ⟪C d-d,d⟫_ℝ
  let G := fun r => l r-r*A-r^2*B/2
  let D := fun r => ⟪channelScore π₀ u (X r),d⟫_ℝ-A-r*B
  have der (r : ℝ) : HasDerivAt G (D r) r := by
    have dx : HasDerivAt X d r := by simpa [X] using ((hasDerivAt_id r).smul_const d).const_add x
    have dl : HasDerivAt l ⟪channelScore π₀ u (X r),d⟫_ℝ r :=
      (hasFDerivAt_log_normalizer π₀ h₂ u (X r)).comp_hasDerivAt r dx
    convert (dl.sub ((hasDerivAt_id r).mul_const A)).sub ((((hasDerivAt_id r).pow 2).mul_const B).div_const 2) using 1 <;> first | rfl | (dsimp [D];ring)
  have est := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=G) (C:=K*‖d‖^3)
    (fun r _ => (der r).hasDerivWithinAt) (fun r hr => ?_)
  · simpa [G,l,X,A,B,C,d,Real.norm_eq_abs,sub_sub,add_assoc,add_left_comm,add_comm] using est
  · have inBall : X r∈closedBall (0:E) R :=
      (convex_closedBall (0:E) R).add_smul_sub_mem hx hy ⟨hr.1,hr.2.le⟩
    let V := posteriorMean π₀ u (X r) - posteriorMean π₀ u x - C (r • d)
    have v : ‖V‖≤K*‖r • d‖^2 := by
      simpa only [V,C,X,add_sub_cancel_left] using km u hu x hx (X r) inBall
    have eq : D r=⟪V,d⟫_ℝ := by
      dsimp only [D,V,A,B,X,channelScore,C]
      simp only [inner_sub_left,inner_add_left,map_smul,real_inner_smul_left];ring
    rw [eq]
    have small : ‖r • d‖≤‖d‖ := by
      rw [norm_smul,Real.norm_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le
    calc
      ‖⟪V,d⟫_ℝ‖ ≤ ‖V‖*‖d‖ := norm_inner_le_norm _ _
      _ ≤ (K*‖d‖^2)*‖d‖ := by
        apply mul_le_mul_of_nonneg_right (v.trans _) (norm_nonneg _)
        gcongr
      _ = _ := by ring

def logTimeSlope (u : ℝ) (z : E) : ℝ :=
  ⟪z-posteriorMean π₀ u z,posteriorMean π₀ u z⟫_ℝ-operatorTrace (posteriorCovariance π₀ u z)

/-- Uniform bound for the time increment of the physical density, evaluated
at the cell endpoint but with the time derivative taken at the start. -/
theorem time_density_taylor (h₂ : MemLp id 2 π₀) (a b R : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ u h : ℝ, 0≤h → a≤u → u+h≤b → ∀ x∈closedBall (0:E) R,
      ∀ y∈closedBall (0:E) R,
      |log (normalizer π₀ (u+h) y)-log (normalizer π₀ u y)-h*logTimeSlope π₀ u x|
        ≤ K*(h+‖y-x‖)*h := by
  let S := Icc a b ×ˢ closedBall (0:E) R
  let g := fun p : ℝ × E => logTimeSlope π₀ p.1 p.2
  have m := contDiff_posteriorMean_joint π₀
  have c : ContDiff ℝ ∞ g := ((contDiff_snd.sub m).inner ℝ m).sub
    ((operatorTrace (ι:=ι)).contDiff.comp (occupation_contDiff_covariance π₀ h₂))
  obtain ⟨K,lip⟩ := c.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_Icc a b).prod (convex_closedBall (0:E) R)) (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨K,K.2,?_⟩
  intro u h hh hu hb x hx y hy
  have deriv (r : ℝ) := (hasDerivAt_log_normalizer_time π₀ h₂ r y).sub ((hasDerivAt_id r).mul_const (g (u,x)))
  have eq := norm_image_sub_le_of_norm_deriv_le_segment' (a:=u) (b:=u+h) (C:=(K:ℝ)*(h+‖y-x‖))
    (fun r _ => (deriv r).hasDerivWithinAt) (fun r hr => ?_) (u+h) ⟨by linarith,le_rfl⟩
  · simp only [id_eq,Real.norm_eq_abs,add_sub_cancel_left] at eq
    convert eq using 1;congr 1;dsimp [g];ring
  · change ‖g (r,y)-1*g (u,x)‖≤_
    rw [one_mul,←dist_eq_norm]
    apply (lip.dist_le_mul (x:=(r,y)) (y:=(u,x)) ⟨⟨hu.trans hr.1,hr.2.le.trans hb⟩,hy⟩ ⟨⟨hu,by linarith⟩,hx⟩).trans
    apply mul_le_mul_of_nonneg_left _ K.2
    rw [Prod.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1),dist_eq_norm]
    apply max_le <;> linarith [norm_nonneg (y-x),hr.2]

end SqrtDiffusion.November.CorrectedDriver
