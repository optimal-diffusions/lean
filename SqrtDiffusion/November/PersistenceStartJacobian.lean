import SqrtDiffusion.November.PersistenceFlowTaylor
import SqrtDiffusion.November.PersistenceFlowRemainder
import SqrtDiffusion.November.PersistenceVariationalSystem

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1500000

/-- The initial-point Fréchet derivative of the actual probability flow is the
solution of the covariance variational ODE at every time in the full interval. -/
theorem persistence_startFlow_jacobian (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (z : E) :
    let Z := startFlow π₀ hD hm s H hH
    let C := fun t => posteriorCovariance π₀ (s+t) (Z z t)
    ∃ J : ℝ → E →L[ℝ] E, J 0=ContinuousLinearMap.id ℝ E ∧
      (∀ t∈Icc 0 H,HasDerivWithinAt J ((C t).comp (J t)) (Icc 0 H) t) ∧
      ∀ v∈Icc 0 H, HasFDerivAt (fun y => Z y v) (J v) z := by
  intro Z C
  have hπ := memLp_prior_of_nn_moment π₀ hm
  have cz : Continuous (Z z) := (continuous_startFlow_pair π₀ hD hm s H hH).comp (continuous_const.prodMk continuous_id)
  let pair := fun t : ℝ => (s+t,Z z t)
  let cov := fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2
  have hp : Continuous pair := (continuous_const.add continuous_id).prodMk cz
  have cc : Continuous C := Continuous.comp (g:=cov) (f:=pair) (occupation_contDiff_covariance π₀ hπ).continuous hp
  obtain ⟨J,init,der⟩ := persistence_variational_system hH C cc
  refine ⟨J,init,der,?_⟩
  obtain ⟨R,inside⟩ := persistence_flow_cylinder π₀ (s:=s) hD hm hH z
  obtain ⟨B,hB,taylor⟩ := persistence_cylinder_taylor π₀ hπ s (s+H) R
  obtain ⟨G,hG,lip⟩ := exists_reverseDrift_uniform_norm_sub_bound π₀ hπ 0 s (s+H) R
  obtain ⟨K₀,hK⟩ := isCompact_Icc.bddAbove_image (cc.norm.continuousOn (s:=Icc 0 H))
  let K := max K₀ 1
  have kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  have cb (t) (ht : t∈Icc 0 H) : ‖C t‖≤K := (hK ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  have z0 (y) : Z y 0=y := persistence_flow_initial π₀ hD hm hH y
  have zm := inside z (Metric.mem_closedBall_self (by norm_num : (0:ℝ)≤1))
  intro v hv
  apply persistence_fderiv_of_quadratic (K:=B*exp (G*H)^2/K*exp (K*H)) _ _ _ (mul_nonneg (div_nonneg (mul_nonneg hB (sq_nonneg _)) kp.le) (exp_pos _).le)
  intro y hy
  let U := fun t => Z y t-Z z t
  let V := fun t => J t (y-z)
  let d := fun t => posteriorMean π₀ (s+t) (Z y t)-posteriorMean π₀ (s+t) (Z z t)
  have dU (t) (ht : t∈Icc 0 H) : HasDerivWithinAt U (d t) (Icc 0 H) t :=
    (startFlow_deriv π₀ hD hm s H hH y ht).sub (startFlow_deriv π₀ hD hm s H hH z ht)
  have dV (t) (ht : t∈Icc 0 H) : HasDerivWithinAt V (C t (V t)) (Icc 0 H) t := by
    exact (ContinuousLinearMap.apply ℝ E (y-z)).hasFDerivAt.comp_hasDerivWithinAt t (der t ht)
  have mem (t) (ht : t∈Icc 0 H) : s+t∈Icc s (s+H) := ⟨le_add_of_nonneg_right ht.1,add_le_add_right ht.2 _⟩
  have vel (t : ℝ) (ht : t∈Icc 0 H) : ‖d t‖≤G*‖U t‖ := by
    have hh := lip (s+t) (mem t ht) (Z y t) (inside y hy t ht) (Z z t) (zm t ht)
    simpa only [reverseDrift,add_zero,one_smul,zero_smul,sub_zero] using hh
  exact persistence_variational_error kp hB hG U V d C (x:=y-z)
    (by change Z y 0-Z z 0=y-z;rw [z0,z0]) (by change J 0 (y-z)=y-z;rw [init];rfl) dU dV
    vel
    cb (fun t ht => taylor (s+t) (mem t ht) (Z z t) (zm t ht) (Z y t) (inside y hy t ht)) hv

end SqrtDiffusion.November
