import SqrtDiffusion.November.CorrectedDriverPhysicalAdjoint

set_option warningAsError true
set_option maxHeartbeats 900000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0≤η) (e1 : η≤1) (hab : a≤b) (ξ : C(unitInterval, EuclideanSpace ℝ ι))

/-- Each frozen Brownian slice has Lipschitz occupation mass on any prescribed
spatial ball, even for a prior of unbounded support. -/
theorem frozen_mass_lipschitz_ball (R : ℝ) :
    ∃ L, LipschitzOnWith L (fun z => frozenWeightMass π₀ hD hm ep e1 hab (z,ξ)) (closedBall 0 R) := by
  let Y := frozenCurve π₀ hD hm ep e1 hab ξ
  let T := b-a
  let s := fun r : ℝ => b-T*r
  have tp : 0≤T := sub_nonneg.mpr hab
  let g := fun p : ℝ×E => sqrt (covarianceEnergy π₀ p.1 p.2)
  have cg := contDiff_physical_speed π₀ (memLp_prior_of_nn_moment π₀ hm)
  have cp := frozen_continuous_pair π₀ hD hm ep e1 hab ξ
  obtain ⟨K,bd⟩ := (isCompact_univ.prod (isCompact_closedBall (0:E) R)).bddAbove_image cp.norm.continuousOn
  let B := closedBall (0:E) K
  let S := Icc a b ×ˢ B
  have cv : Convex ℝ S := (convex_Icc ..).prod (convex_closedBall ..)
  have compact : IsCompact S := isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨L,lip⟩ := cg.contDiffOn.exists_lipschitzOnWith (by simp) cv compact
  refine ⟨⟨T*L,mul_nonneg tp L.coe_nonneg⟩,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro y hy z hz
  let f := fun x (r : ℝ) => g (s r,Y x r)
  have c (x : E) : Continuous (f x) := by
    change Continuous (g ∘ fun r : ℝ => (s r,Y x r))
    exact cg.continuous.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk (Y x).continuous)
  have ins (x : E) (hx : x∈closedBall 0 R) (r : I) : (s r,Y x r)∈S := by
    refine ⟨(reversedClock hab r).2,?_⟩
    exact (mem_closedBall_zero_iff.mpr (bd ⟨(r,x),⟨mem_univ _,hx⟩,rfl⟩))
  have fb (r : ℝ) (hr : r∈Icc 0 1) : ‖f y r-f z r‖≤L*‖y-z‖ := by
    let u : I := ⟨r,hr⟩
    have h := lip.dist_le_mul (x:=(s u,Y y u)) (y:=(s u,Y z u)) (ins y hy u) (ins z hz u)
    change dist (f y r) (f z r)≤(L:ℝ)*dist (s r,Y y r) (s r,Y z r) at h
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (frozen_endpoint_contraction π₀ hD hm ep e1 hab ξ y z r hr) L.coe_nonneg)
  change ‖T*(∫ r in (0:ℝ)..1,f y r)-T*(∫ r in (0:ℝ)..1,f z r)‖≤T*L*‖y-z‖
  rw [←mul_sub,←intervalIntegral.integral_sub ((c y).intervalIntegrable 0 1) ((c z).intervalIntegrable 0 1),
    norm_mul,Real.norm_of_nonneg tp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ tp
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun r => f y r-f z r) (C:=(L:ℝ)*‖y-z‖) (fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      exact fb r ⟨hr.1.le,hr.2⟩)
  simpa using b

end SqrtDiffusion.November.CorrectedDriver
