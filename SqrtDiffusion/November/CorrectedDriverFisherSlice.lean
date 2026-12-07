import SqrtDiffusion.November.CorrectedDriverLocalStein
import SqrtDiffusion.November.FrozenOccupationStein

set_option warningAsError true
set_option maxHeartbeats 1100000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology NNReal unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι

private theorem local_clip_lip (S : E→ℝ) (sp : ∀ x,0≤S x) {rate q b : ℝ} (hr : 0≤rate) (hq : 0≤q)
    (localS : ∀ R : ℝ, ∃ K,LipschitzOnWith K S (closedBall 0 R)) (R : ℝ) :
    ∃ L,LipschitzOnWith L (fun z => b^2*exp (min (rate*S z) (2*q))) (closedBall 0 R) := by
  obtain ⟨K,ks⟩ := localS R
  obtain ⟨C,ce⟩ := (Real.contDiff_exp (n:=1)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc 0 (2*q)) isCompact_Icc
  let k := b^2*(C:ℝ)*rate*K
  have kp : 0≤k := by dsimp [k];positivity
  refine ⟨⟨k,kp⟩,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  let m := fun x => min (rate*S x) (2*q)
  have mem (x : E) : m x∈Icc 0 (2*q) := ⟨le_min (mul_nonneg hr (sp x)) (by linarith),min_le_right _ _⟩
  have hx' : ‖exp (m x)-exp (m y)‖≤C*‖m x-m y‖ := ce.dist_le_mul _ (mem x) _ (mem y)
  have hmin : ‖m x-m y‖≤‖rate*S x-rate*S y‖ := by
    simpa only [m,id_eq,dist_eq_norm,NNReal.coe_one,one_mul] using ((LipschitzWith.id.min_const (2*q)).dist_le_mul (rate*S x) (rate*S y))
  rw [←mul_sub,norm_mul,Real.norm_of_nonneg hr] at hmin
  have hb := mul_le_mul_of_nonneg_left (ks.dist_le_mul x hx y hy) hr
  have est := mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_left (hmin.trans hb) C.coe_nonneg)) (sq_nonneg b)
  change ‖b^2*exp (m x)-b^2*exp (m y)‖≤k*‖x-y‖
  rw [←mul_sub,norm_mul,Real.norm_of_nonneg (sq_nonneg b)]
  rw [dist_eq_norm] at est
  dsimp only [k];nlinarith only [est]

private theorem continuous_of_ball_lipschitz (f : E→ℝ) (loc : ∀ R : ℝ,∃ L,LipschitzOnWith L f (closedBall 0 R)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let R := ‖x‖+1
  have inside : x∈ball (0:E) R := by simp [R]
  exact ((loc R).choose_spec.continuousOn (x:=x) (ball_subset_closedBall inside)).continuousAt
    (mem_of_superset (isOpen_ball.mem_nhds inside) ball_subset_closedBall)

variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0≤η) (e1 : η≤1) (hab : a≤b)

/-- Scaled spatial Stein at a prefix endpoint with the actual frozen strong
response and its physical covector. Only the summed cross flux needs L¹. -/
theorem frozen_fisher_slice (ξ : C(unitInterval, EuclideanSpace ℝ ι)) {rate q : ℝ} (hr : 0≤rate) (hq : 0≤q) :
    let Q := outputLaw π₀ b
    let S := fun z => frozenWeightMass π₀ hD hm ep e1 hab (z,ξ)
    let w := fun z => frozenPrefixCovector π₀ hD hm ep e1 hab (z,ξ)
    let W := fun z => exp (min (rate*S z) (2*q))
    let slope := fun z => if rate*S z<2*q then rate*exp (rate*S z) else 0
    let X := fun z => (1-η)^2*slope z*⟪w z,posteriorSteinVector π₀ b z⟫_ℝ
    Integrable X Q →
      (∫ z,(1-η)^2*W z*covarianceEnergy π₀ b z ∂Q) =
        (∫ z,(1-η)^2*W z*(posteriorFisherInformation π₀ b z-operatorTrace (posteriorCovariance π₀ b z)) ∂Q) -
        ∫ z,X z ∂Q := by
  intro Q S w W slope X ix
  let e := EuclideanSpace.basisFun ι ℝ
  have sp (x : E) : 0≤S x := mul_nonneg (sub_nonneg.mpr hab)
    (intervalIntegral.integral_nonneg zero_le_one (fun r _ => sqrt_nonneg _))
  have loc := local_clip_lip S sp (b:=1-η) hr hq (frozen_mass_lipschitz_ball π₀ hD hm ep e1 hab ξ)
  let U := fun z => (1-η)^2*W z
  have cu : Continuous U := continuous_of_ball_lipschitz U loc
  have bd (x : E) : ‖U x‖≤(1-η)^2*exp (2*q) := by
    change ‖(1-η)^2*exp _‖≤_
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (min_le_right _ _)) (sq_nonneg _)
  have one (x : E) (i : ι) : lineDeriv ℝ U x (e i)*posteriorSteinCoordinate π₀ b x (e i)=
      ((1-η)^2*slope x)*(⟪w x,e i⟫_ℝ*⟪e i,posteriorSteinVector π₀ b x⟫_ℝ) := by
    rw [show lineDeriv ℝ U x (e i)=_ from scaled_clipped_lineDeriv S rate q (1-η) x (e i)
      (frozenPrefixCovector_basis π₀ hD hm ep e1 hab ξ x i),posteriorSteinCoordinate_eq_inner]
    dsimp only [slope];split <;> ring
  have xc : (fun x => ∑ i,lineDeriv ℝ U x (e i)*posteriorSteinCoordinate π₀ b x (e i))=X := by
    funext x
    simp_rw [one,←Finset.mul_sum,e.sum_inner_mul_inner]
    rfl
  have h := physical_spatial_stein_on_balls π₀ (memLp_prior_of_nn_moment π₀ hm) b U cu bd loc
  dsimp only at h
  rw [xc] at h
  exact h ix

end SqrtDiffusion.November.CorrectedDriver
