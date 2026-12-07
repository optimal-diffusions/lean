import SqrtDiffusion.November.CorrectedDriverRecovery

set_option warningAsError true
set_option maxHeartbeats 1300000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

private theorem right_cell_error {t u : ℝ} (tu : t≤u) (v : E) {g : ℝ→E} (cg : Continuous g) {tol : ℝ}
    (osc : ∀ r∈Icc t u,‖v-g r‖≤tol) :
    ‖(u-t) • v - ∫ r in t..u,g r‖≤tol*(u-t) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=t) (b:=u)
    (f:=fun r => v-g r) (C:=tol) (fun r hr => by rw [uIoc_of_le tu] at hr;exact osc r ⟨hr.1.le,hr.2⟩)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (cg.intervalIntegrable _ _),
    intervalIntegral.integral_const,abs_of_nonneg (sub_nonneg.mpr tu)] at h
  exact h

/-- The same nodal operation converges uniformly in the backward prefix to
the corrected increment on the actual forward path. -/
theorem recover_forward_uniform {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η) (hab : a≤b)
    (w : Ω) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop,∀ k≤2^n,
      ‖recoverNode π₀ η hab n k (forwardNodes π₀ η hab n w) -
        increment π₀ hD hm ep.le hab w (node hab n (2^n-k)) ⟨b,hab,le_rfl⟩‖<ε := by
  let X := reverseSolutionPath π₀ hD hm ep.le hab w
  let Df : ℝ×E→E := fun p => backwardDrift π₀ η p.1 p.2
  let M : ℝ×E→E := fun p => posteriorMean π₀ p.1 p.2
  have cm : Continuous M := continuous_posteriorMean_joint π₀ (memLp_prior_of_nn_moment π₀ hm)
  have cd : Continuous Df := cm.neg.add ((cm.sub continuous_snd).const_smul η)
  let g := fun r => Df (r,forcingExtension hab X r)
  have cg : Continuous g := cd.comp (continuous_id.prodMk (forcingExtension hab X).continuous)
  let σ := sqrt (2*η)
  have sp : 0<σ := sqrt_pos.mpr (by positivity)
  let T := b-a
  have tp : 0≤T := sub_nonneg.mpr hab
  let tol := ε*σ/(3+T)
  have tolp : 0<tol := div_pos (mul_pos he sp) (by linarith)
  have room : σ⁻¹*(2*tol+T*tol)<ε := by
    have eq : tol*(3+T)=ε*σ := by dsimp [tol];field_simp
    rw [inv_mul_lt_iff₀ sp];nlinarith only [eq,tolp]
  obtain ⟨R,hr⟩ := euler_compact_containment π₀ hD hm ep.le hab w
  let C := Icc a b ×ˢ closedBall (0:E) (max R ‖X‖)
  have cc : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨d,dp,modD⟩ := Metric.uniformContinuousOn_iff.mp (cc.uniformContinuousOn_of_continuous cd.continuousOn) (tol/2) (half_pos tolp)
  obtain ⟨v,vp,modG⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc a b) cg.continuousOn) (tol/2) (half_pos tolp)
  let e : Icc a b := ⟨b,hab,le_rfl⟩
  filter_upwards [physical_nodes_uniform π₀ hD hm ep.le hab w (lt_min dp tolp),
    (tendsto_dyadicMeshWidth a b).eventually_lt_const vp] with n close hn
  let N := 2^n
  let i := backIndex N
  let u := fun j => node hab n (N-j)
  let h := dyadicMeshWidth a b n
  let Y := fun j => forwardNodes π₀ η hab n w (i j)
  let A := fun j => Df ((u j).val,Y j)
  let V := fun k => ∑ j∈Finset.range k,h • A j
  let I := fun k => ∫ r in (u k).val..b,g r
  have h0 : 0≤h := dyadicMeshWidth_nonneg hab n
  have start : u 0=e := by ext;simp [u,node,N,e]
  have ends (j : ℕ) : ‖Y j-X (u j)‖<min d tol := close (N-j) (Nat.sub_le _ _)
  have row (j : ℕ) (hj : j<N) : ‖h • A j-(∫ r in (u (j+1)).val..(u j).val,g r)‖≤tol*h := by
    have ix : N-j=(N-(j+1))+1 := by omega
    have eq : (u j).val-(u (j+1)).val=h := by
      dsimp only [u];nth_rw 1 [ix];exact node_width hab n _ (by dsimp only [N] at *;omega)
    have le : (u (j+1)).val≤(u j).val := by linarith
    rw [←eq]
    apply right_cell_error le (A j) cg
    intro t ht
    have ymem : ((u j).val,Y j) ∈ C := ⟨(u j).2,by simpa only [mem_closedBall,dist_zero_right,Y,forwardNodes,i,backIndex,N] using (hr n (N-j) (Nat.sub_le _ _)).trans (le_max_left R ‖X‖)⟩
    have xmem : ((u j).val,X (u j)) ∈ C := ⟨(u j).2,by simpa only [mem_closedBall,dist_zero_right] using (ContinuousMap.norm_coe_le_norm X (u j)).trans (le_max_right R ‖X‖)⟩
    have a1 := modD _ ymem _ xmem (by rw [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg),dist_eq_norm];exact (ends j).trans_le (min_le_left _ _))
    have a2 := modG _ (u j).2 _ ⟨(u (j+1)).2.1.trans ht.1,ht.2.trans (u j).2.2⟩
      (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)];linarith [ht.1])
    have equal : Df ((u j).val,X (u j))=g (u j) := by dsimp only [g];rw [forcingExtension_of_mem _ _ (u j).2]
    rw [equal] at a1
    change dist (A j) (g t)≤tol
    exact (dist_triangle _ (g (u j)) _).trans (by linarith)
  have err k (hk : k≤N) : ‖V k-I k‖≤(k:ℝ)*h*tol := by
    induction k with
    | zero => simp [V,I,start,e]
    | succ k ih =>
      have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cg.intervalIntegrable (u (k+1)).val (u k).val) (cg.intervalIntegrable (u k).val b)
      have eq : V (k+1)-I (k+1)=(V k-I k)+(h • A k-∫ r in (u (k+1)).val..(u k).val,g r) := by
        dsimp only [V,I];rw [Finset.sum_range_succ,←add];abel
      rw [eq];apply (norm_add_le ..).trans
      have v := add_le_add (ih (Nat.le_of_succ_le hk)) (row k hk)
      push_cast;linarith
  intro k hk
  have tbound : (k:ℝ)*h≤T := by dsimp only [T];rw [←width_total (a:=a) (b:=b) n];gcongr;exact_mod_cast hk
  have ve := (err k hk).trans (mul_le_mul_of_nonneg_right tbound tolp.le)
  have back := physical_backward_increment π₀ hD hm ep.le hab w (u k) e
  have J : I k=(∫ r in (u k).val..b,(-η) • forcingExtension hab X r -
      (1-η) • posteriorMean π₀ r (forcingExtension hab X r)) := by
    dsimp only [I,g,Df];simp_rw [backward_drift_score]
  change X (u k)-X e = σ • increment π₀ hD hm ep.le hab w (u k) e + _ at back
  rw [←J] at back
  let G := increment π₀ hD hm ep.le hab w (u k) e
  have sigma : (X (u k)-X e)-I k=σ • G := by rw [back,add_sub_cancel_right]
  have val : recoverNode π₀ η hab n k (forwardNodes π₀ η hab n w)-G =
      σ⁻¹ • ((Y k-X (u k))-(Y 0-X (u 0))-(V k-I k)) := by
    change σ⁻¹ • ((Y k-Y 0)-V k)-G=_
    rw [show G=σ⁻¹ • ((X (u k)-X e)-I k) by rw [sigma,smul_smul,inv_mul_cancel₀ sp.ne',one_smul],←smul_sub,start]
    congr 1;abel
  change ‖recoverNode π₀ η hab n k (forwardNodes π₀ η hab n w)-G‖<ε
  rw [val,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr sp.le)]
  apply lt_of_le_of_lt _ room
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr sp.le)
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_sub_le ..) ve).trans
  linarith [(ends k).le.trans (min_le_right _ _),(ends 0).le.trans (min_le_right _ _)]

end SqrtDiffusion.November.CorrectedDriver
