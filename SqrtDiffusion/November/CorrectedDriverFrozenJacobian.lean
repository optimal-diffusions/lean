import SqrtDiffusion.November.CorrectedDriverFrozenContraction
import SqrtDiffusion.November.PersistenceStartJacobian

set_option warningAsError true
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0≤η) (e1 : η≤1) (hab : a≤b) (ξ : C(unitInterval, EuclideanSpace ℝ ι))

def unitJacobian (η a b v : ℝ) (x : E) : E →L[ℝ] E :=
  (b-a) • ((-η) • ContinuousLinearMap.id ℝ E-(1-η) • posteriorCovariance π₀ (b-(b-a)*v) x)

/-- Fréchet derivative of the strong backward solution in its initial endpoint,
at every time under the identical frozen continuous forcing. -/
theorem frozen_endpoint_jacobian (z : E) :
    let Y := frozenCurve π₀ hD hm ep e1 hab ξ
    let A := fun v => unitJacobian π₀ η a b v (Y z v)
    ∃ J : ℝ → E →L[ℝ] E, J 0=ContinuousLinearMap.id ℝ E ∧
      (∀ v∈Icc 0 1,HasDerivWithinAt J ((A v).comp (J v)) (Icc 0 1) v) ∧
      ∀ v∈Icc 0 1, HasFDerivAt (fun y => Y y v) (J v) z := by
  intro Y A
  let f := unitDrift π₀ η a b
  let T := b-a
  let s := fun v : ℝ => b-T*v
  have tp : 0≤T := sub_nonneg.mpr hab
  have hπ := memLp_prior_of_nn_moment π₀ hm
  have cs : Continuous s := continuous_const.sub (continuous_const.mul continuous_id)
  let cov := fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2
  have cc : Continuous (fun v => cov (s v,Y z v)) := (occupation_contDiff_covariance π₀ hπ).continuous.comp (cs.prodMk (Y z).continuous)
  have ca : Continuous A := (continuous_const.sub (cc.const_smul (1-η))).const_smul T
  obtain ⟨J,init,der⟩ := persistence_variational_system zero_le_one A ca
  refine ⟨J,init,der,?_⟩
  obtain ⟨R₀,rb⟩ := isCompact_Icc.bddAbove_image ((Y z).continuous.norm.continuousOn (s:=Icc 0 1))
  let R := R₀+1
  have inside (y : E) (hy : y∈closedBall z 1) (v : ℝ) (hv : v∈Icc 0 1) : Y y v∈closedBall (0:E) R := by
    have diff := frozen_endpoint_contraction π₀ hD hm ep e1 hab ξ y z v hv
    have yb : ‖y-z‖≤1 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hy
    have zb : ‖Y z v‖≤R₀ := rb ⟨v,hv,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    dsimp only [R]
    linarith only [norm_le_norm_sub_add (Y y v) (Y z v),diff,yb,zb]
  have iz := inside z (mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  obtain ⟨B,hB,taylor⟩ := persistence_cylinder_taylor π₀ hπ a b R
  obtain ⟨G,lip⟩ := (unitDrift_field π₀ hD hm ep e1 hab).localLip R
  obtain ⟨K₀,kb⟩ := isCompact_Icc.bddAbove_image (ca.norm.continuousOn (s:=Icc 0 1))
  let K := max K₀ 1
  have kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  have cb (v : ℝ) (hv : v∈Icc 0 1) : ‖A v‖≤K := (kb ⟨v,hv,rfl⟩).trans (le_max_left _ _)
  let B' := T*(1-η)*B
  have bp : 0≤B' := mul_nonneg (mul_nonneg tp (sub_nonneg.mpr e1)) hB
  intro v hv
  apply persistence_fderiv_of_quadratic (K:=B'*exp ((G:ℝ)*1)^2/K*exp (K*1)) _ _ _
    (mul_nonneg (div_nonneg (mul_nonneg bp (sq_nonneg _)) kp.le) (exp_pos _).le)
  intro y hy
  let U := fun t => Y y t-Y z t
  let V := fun t => J t (y-z)
  let d := fun t => f t (Y y t)-f t (Y z t)
  have dU (t : ℝ) (ht : t∈Icc 0 1) : HasDerivWithinAt U (d t) (Icc 0 1) t :=
    frozen_difference_derivative π₀ hD hm ep e1 hab ξ y z t ht
  have dV (t : ℝ) (ht : t∈Icc 0 1) : HasDerivWithinAt V (A t (V t)) (Icc 0 1) t :=
    (ContinuousLinearMap.apply ℝ E (y-z)).hasFDerivAt.comp_hasDerivWithinAt t (der t ht)
  have vel (t : ℝ) (ht : t∈Icc 0 1) : ‖d t‖≤(G:ℝ)*‖U t‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp (lip t ht) (inside y hy t ht) (iz t ht)
  have rem (t : ℝ) (ht : t∈Icc 0 1) : ‖d t-A t (U t)‖≤B'*‖U t‖^2 := by
    have st : s t∈Icc a b := (reversedClock hab ⟨t,ht⟩).2
    let m := posteriorMean π₀ (s t)
    let C := posteriorCovariance π₀ (s t) (Y z t)
    let e := m (Y y t)-m (Y z t)-C (U t)
    have eq : d t-A t (U t) = -(T • ((1-η) • e)) := by
      dsimp only [d,A,f,e,m,C,U,T,s,unitJacobian,unitDrift]
      simp only [backward_drift_score,smul_apply,sub_apply,ContinuousLinearMap.id_apply,smul_sub]
      abel
    rw [eq,norm_neg,norm_smul,norm_smul,Real.norm_of_nonneg tp,Real.norm_of_nonneg (sub_nonneg.mpr e1)]
    calc
      _≤T*((1-η)*(B*‖U t‖^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (taylor (s t) st _ (iz t ht) _ (inside y hy t ht)) (sub_nonneg.mpr e1)) tp
      _=B'*‖U t‖^2 := by dsimp only [B'];ring
  exact persistence_variational_error kp bp G.coe_nonneg U V d A (x:=y-z)
    (by simpa [U] using frozen_difference_integral π₀ hD hm ep e1 hab ξ y z 0 (left_mem_Icc.mpr zero_le_one))
    (by change J 0 (y-z)=y-z;rw [init];rfl) dU dV vel cb rem hv

theorem frozen_lipschitz (v : I) : LipschitzWith 1 (fun z => frozenCurve π₀ hD hm ep e1 hab ξ z v) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro y z
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using frozen_endpoint_contraction π₀ hD hm ep e1 hab ξ y z v v.2

theorem frozen_continuous_pair : Continuous (fun p : I × E => frozenCurve π₀ hD hm ep e1 hab ξ p.2 p.1) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1 (frozen_lipschitz π₀ hD hm ep e1 hab ξ)
  intro z
  exact (frozenCurve π₀ hD hm ep e1 hab ξ z).continuous.comp continuous_subtype_val

theorem frozen_jacobian_norm (v : I) (z : E) :
    ‖fderiv ℝ (fun y => frozenCurve π₀ hD hm ep e1 hab ξ y v) z‖≤1 :=
  norm_fderiv_le_of_lipschitz ℝ (frozen_lipschitz π₀ hD hm ep e1 hab ξ v)

end SqrtDiffusion.November.CorrectedDriver
