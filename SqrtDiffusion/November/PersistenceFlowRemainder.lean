import SqrtDiffusion.November.PersistenceFlowVolume

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Two applications of Gronwall give a quadratic error for a solution of the
variational equation against the actual trajectory difference. -/
theorem persistence_variational_error {H K B G : ℝ} (hK : 0<K) (hB : 0≤B) (hG : 0≤G)
    (D W d : ℝ → E) (C : ℝ → E →L[ℝ] E) {x : E} (D0 : D 0=x) (W0 : W 0=x)
    (dD : ∀ t∈Icc 0 H, HasDerivWithinAt D (d t) (Icc 0 H) t)
    (dW : ∀ t∈Icc 0 H, HasDerivWithinAt W (C t (W t)) (Icc 0 H) t)
    (vl : ∀ t∈Icc 0 H, ‖d t‖≤G*‖D t‖)
    (cl : ∀ t∈Icc 0 H, ‖C t‖≤K)
    (rem : ∀ t∈Icc 0 H, ‖d t-C t (D t)‖≤B*‖D t‖^2) {v : ℝ} (hv : v∈Icc 0 H) :
    ‖D v-W v‖ ≤ (B*(exp (G*H))^2 / K * exp (K*H)) * ‖x‖^2 := by
  let M := exp (G*H)
  have Db (t) (ht : t∈Icc 0 H) : ‖D t‖≤‖x‖*M := by
    have est := interval_ode_norm_le (fun a ha => (dD a ha).continuousWithinAt) dD
      (δ:=‖x‖) (ε:=0) (by rw [D0]) (fun a ha => by simpa only [add_zero] using vl a ha) t ht
    rw [gronwallBound_ε0, sub_zero] at est
    exact est.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hG)) (norm_nonneg _))
  let Q := B*(‖x‖*M)^2
  have qpos : 0≤Q := mul_nonneg hB (sq_nonneg _)
  have der (t) (ht : t∈Icc 0 H) := (dD t ht).sub (dW t ht)
  have bound (t) (ht : t∈Icc 0 H) : ‖d t-C t (W t)‖≤K*‖D t-W t‖+Q := by
    calc
      _ = ‖C t (D t-W t)+(d t-C t (D t))‖ := by rw [map_sub];congr 1;abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (((C t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (cl t ht) (norm_nonneg _)))
        ((rem t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Db t ht) 2) hB))
  have est := interval_ode_norm_le (fun t ht => (der t ht).continuousWithinAt) der (δ:=0) (C:=K) (ε:=Q)
    (by simp [D0,W0]) bound v hv
  simp only [gronwallBound_of_K_ne_0 hK.ne',sub_zero,zero_mul,zero_add] at est
  calc
    _ ≤ _ := est
    _ ≤ Q/K * exp (K*H) := mul_le_mul_of_nonneg_left
      ((sub_le_self _ (by norm_num : (0:ℝ)≤1)).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hK.le))) (div_nonneg qpos hK.le)
    _ = _ := by dsimp [Q,M];ring

/-- A uniform quadratic estimate on the unit ball identifies the Fréchet derivative. -/
theorem persistence_fderiv_of_quadratic (f : E → E) (J : E →L[ℝ] E) (x : E)
    {K : ℝ} (hK : 0≤K)
    (h : ∀ y∈Metric.closedBall x 1, ‖f y-f x-J (y-x)‖≤K*‖y-x‖^2) :
    HasFDerivAt f J x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have pos : 0<min 1 (ε/(K+1)) := lt_min zero_lt_one (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0:E) pos] with w hw
  have bw : ‖w‖<min 1 (ε/(K+1)) := by simpa [Metric.mem_ball] using hw
  have he : ‖w‖*(K+1)<ε := (lt_div_iff₀ (by linarith)).mp (lt_of_lt_of_le bw (min_le_right _ _))
  have inside : x+w∈Metric.closedBall x 1 := by
    simpa [Metric.mem_closedBall,dist_eq_norm] using (le_of_lt (lt_of_lt_of_le bw (min_le_left _ _)))
  have H := h (x+w) inside
  simp only [add_sub_cancel_left] at H
  exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_right (show K*‖w‖≤ε by linarith [norm_nonneg w]) (norm_nonneg w)])

end SqrtDiffusion.November
