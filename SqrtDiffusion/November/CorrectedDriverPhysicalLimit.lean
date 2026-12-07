import SqrtDiffusion.November.CorrectedDriverOverlap
import SqrtDiffusion.November.PersistenceEulerLimit
import SqrtDiffusion.November.CorrectedDriverPath

set_option warningAsError true
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped Topology ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι

private theorem row_error {g : ℝ→E} (cg : Continuous g) {t u tol : ℝ} (tu : t≤u)
    (osc : ∀ r∈Icc t u,‖g r-g t‖≤tol) :
    ‖(u-t) • g t - ∫ r in t..u,g r‖≤tol*(u-t) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=t) (b:=u)
    (f:=fun r => g t-g r) (C:=tol) (fun r hr => by
      rw [uIoc_of_le tu] at hr;rw [norm_sub_rev];exact osc r ⟨hr.1.le,hr.2⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (cg.intervalIntegrable _ _),
      intervalIntegral.integral_const,abs_of_nonneg (sub_nonneg.mpr tu)] at h
  exact h

/-- Strong convergence at every dyadic node on the original absolute-time
interval, to the sealed physical reverseSolutionPath for the same forcing. -/
theorem physical_nodes_uniform (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0≤η) (hab : a≤b) (w : Ω) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop,∀ j≤2^n,
      ‖eulerState π₀ η hab n j w-reverseSolutionPath π₀ hD hm ep hab w (node hab n j)‖<ε := by
  let X := reverseSolutionPath π₀ hD hm ep hab w
  let g := fun t => reverseDrift π₀ η t (forcingExtension hab X t)
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  have cg : Continuous g := (continuous_reverseDrift_joint π₀ h₂ η).comp
    (continuous_id.prodMk (forcingExtension hab X).continuous)
  obtain ⟨R,hR⟩ := euler_compact_containment π₀ hD hm ep hab w
  obtain ⟨K,lip⟩ := exists_reverseDrift_uniform_lipschitz π₀ h₂ η a b (max R ‖X‖)
  let T := b-a
  have t0 : 0≤T := sub_nonneg.mpr hab
  let B := (T+1)*exp ((K:ℝ)*T)
  have b0 : 0<B := by dsimp [B];positivity
  let tol := min ε 1/(2*B)
  have pos : 0<tol := div_pos (lt_min he zero_lt_one) (by positivity)
  have room : T*tol*exp ((K:ℝ)*T)<min ε 1 := by
    have h : B*tol = min ε 1/2 := by dsimp [tol];field_simp
    have d : T*exp ((K:ℝ)*T)≤B := by dsimp [B];linarith [exp_pos ((K:ℝ)*T)]
    nlinarith only [mul_le_mul_of_nonneg_right d pos.le,h,lt_min he zero_lt_one]
  obtain ⟨δ,dp,osc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc a b) cg.continuousOn) tol pos
  filter_upwards [(tendsto_dyadicMeshWidth a b).eventually_lt_const dp] with n hn
  let N := 2^n
  let u := node hab n
  let h := dyadicMeshWidth a b n
  let Y := fun j => eulerState π₀ η hab n j w
  let err := fun j => ‖Y j-X (u j)‖
  have h0 : 0≤h := dyadicMeshWidth_nonneg hab n
  have Nh : (N:ℝ)*h=T := by simpa only [N,Nat.cast_pow,Nat.cast_ofNat] using (width_total (a:=a) (b:=b) n)
  have initial : err 0=0 := by
    have at0 : u 0=⟨a,le_rfl,hab⟩ := by ext;simp [u,node]
    simp [err,Y,eulerState,finiteVariation,forcedNoise,X,at0,reverseSolutionPath_initial]
  have recStep (j : ℕ) (hj : j<N) (_ : err j≤1) :
      err (j+1)≤(1+h*(K:ℝ))*err j+h*tol := by
    have width : (u (j+1)).val-(u j).val=h := node_width hab n j hj
    have tu : (u j).val≤(u (j+1)).val := by linarith
    have q := row_error cg tu (tol:=tol) (fun r hr => by
      apply le_of_lt
      change dist (g r) (g (u j))<tol
      apply osc _ ⟨(u j).2.1.trans hr.1,hr.2.trans (u (j+1)).2.2⟩ _ (u j).2
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
      linarith [hr.2])
    have lipRow := lipschitzOnWith_iff_norm_sub_le.mp (lip (u j).val (u j).2)
      (show Y j∈closedBall (0:E) (max R ‖X‖) by simpa using (hR n j hj.le).trans (le_max_left R ‖X‖))
      (show X (u j)∈closedBall (0:E) (max R ‖X‖) by simpa using (ContinuousMap.norm_coe_le_norm X (u j)).trans (le_max_right R ‖X‖))
    let F := reverseDrift π₀ η (u j)
    have atj : g (u j)=F (X (u j)) := by dsimp only [g,F];rw [forcingExtension_of_mem _ _ (u j).2]
    rw [width,atj] at q
    have fwd := physical_forward_increment π₀ hD hm ep hab w (u j) (u (j+1))
    change X (u (j+1))-X (u j)=sqrt (2*η) • brownianVectorIncrement (u j) (u (j+1)) w+
        ∫ r in (u j).val..(u (j+1)).val,g r at fwd
    have ee := euler_step π₀ η hab n j w
    change Y (j+1)-Y j=h • F (Y j)+sqrt (2*η) • brownianVectorIncrement (u j) (u (j+1)) w at ee
    have eq : Y (j+1)-X (u (j+1))=(Y j-X (u j))+h • (F (Y j)-F (X (u j)))+
        (h • F (X (u j))-(∫ r in (u j).val..(u (j+1)).val,g r)) := by
      rw [sub_eq_iff_eq_add.mp ee,sub_eq_iff_eq_add.mp fwd,smul_sub];abel
    change ‖F (Y j)-F (X (u j))‖≤K*err j at lipRow
    change ‖Y (j+1)-X (u (j+1))‖≤_
    rw [eq];apply (norm_add_le ..).trans
    have first := norm_add_le (Y j-X (u j)) (h • (F (Y j)-F (X (u j))))
    rw [norm_smul,Real.norm_of_nonneg h0] at first
    change _≤err j+_ at first
    nlinarith only [q,first,mul_le_mul_of_nonneg_left lipRow h0]
  have small : (N:ℝ)*h*tol*exp ((K:ℝ)*((N:ℝ)*h))≤1 := by rw [Nh];exact room.le.trans (min_le_right _ _)
  intro j hj
  have boot := persistenceEuler_bootstrap h0 K.2 pos.le err initial small recStep j hj
  apply boot.trans_lt
  have times : (j:ℝ)*h≤T := by rw [←Nh];gcongr
  calc
    (j:ℝ)*h*tol*exp ((K:ℝ)*((j:ℝ)*h)) ≤ T*tol*exp ((K:ℝ)*T) := by gcongr
    _ < ε := room.trans_le (min_le_left _ _)

end SqrtDiffusion.November.CorrectedDriver
