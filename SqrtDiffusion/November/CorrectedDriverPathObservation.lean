import SqrtDiffusion.November.CorrectedDriverRecoveryLimit
import SqrtDiffusion.November.CorrectedDriverLimitLaw
import SqrtDiffusion.November.PersistencePathInterpolation

set_option warningAsError true
set_option maxHeartbeats 900000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" => VectorPath a b ι
local notation "Ω" => E × VectorPath a b ι

def elapsedClock (hab : a≤b) : C(I,Icc a b) :=
  ⟨fun t => ⟨a+(b-a)*t,by constructor <;> nlinarith [t.2.1,t.2.2,mul_nonneg (sub_nonneg.mpr hab) t.2.1,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr t.2.2)]⟩, by fun_prop⟩

def reversedClock (hab : a≤b) : C(I,Icc a b) :=
  ⟨fun t => ⟨b-(b-a)*t,by constructor <;> nlinarith [t.2.1,t.2.2,mul_nonneg (sub_nonneg.mpr hab) t.2.1,mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr t.2.2)]⟩, by fun_prop⟩

theorem clock_at_node (hab : a≤b) {n : ℕ} (i : Fin (2^n+1)) :
    elapsedClock hab (bernstein.z i)=node hab n i := by
  ext;change a+(b-a)*((i:ℝ)/(↑(2^n:ℕ):ℝ))=_
  simp only [node,min_eq_left i.is_le,dyadicMeshPoint,Nat.cast_pow,Nat.cast_ofNat];ring

theorem reversedClock_at_node (hab : a≤b) {n : ℕ} (i : Fin (2^n+1)) :
    reversedClock hab (bernstein.z i)=node hab n (2^n-i.val) := by
  ext;change b-(b-a)*((i:ℝ)/(↑(2^n:ℕ):ℝ))=_
  simp only [node,min_eq_left (Nat.sub_le _ _),dyadicMeshPoint,Nat.cast_sub i.is_le,Nat.cast_pow,Nat.cast_ofNat]
  field_simp;ring

def centeredWiener (hab : a≤b) (w : Path) : C(I,E) :=
  w.comp (elapsedClock hab) - ContinuousMap.const I (w ⟨a,le_rfl,hab⟩)

theorem centeredWiener_measurable (hab : a≤b) : Measurable (centeredWiener (ι:=ι) hab) := by
  apply ContinuousMap.measurable_iff_eval.mpr;intro t
  exact (ContinuousMap.measurable_eval (elapsedClock hab t)).sub (ContinuousMap.measurable_eval _)

private theorem beta_continuous (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀) (η : ℝ) :
    Continuous (fun p : ℝ×E => backwardDrift π₀ η p.1 p.2) := by
  have cm := continuous_posteriorMean_joint π₀ h₂
  exact cm.neg.add ((cm.sub continuous_snd).const_smul η)

/-- Pathwise extraction on the unit parameter r, corresponding to
the actual absolute clock b-(b-a)r. The returned Wiener variance is b-a. -/
def driverFromPath (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η : ℝ) (hab : a≤b) (x : Path) : C(I,E) :=
  let R := reversedClock hab
  let g := fun t => backwardDrift π₀ η t (forcingExtension hab x t)
  have cg : Continuous g := (beta_continuous π₀ h₂ η).comp (continuous_id.prodMk (forcingExtension hab x).continuous)
  let prim : C(ℝ,E) := ⟨fun t => ∫ r in b..t,g r,(intervalIntegral.differentiable_integral_of_continuous (a:=b) cg).continuous⟩
  (sqrt (2*η))⁻¹ • (x.comp R-ContinuousMap.const I (x ⟨b,hab,le_rfl⟩)+prim.comp (⟨fun t => (R t).val,continuous_subtype_val.comp R.continuous⟩ : C(I,ℝ)))

theorem driverFromPath_measurable (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η : ℝ) (hab : a≤b) : Measurable (driverFromPath π₀ h₂ η hab) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let R := reversedClock hab
  let f := fun (x : Path) r => backwardDrift π₀ η r (forcingExtension hab x r)
  have cq : Continuous (fun p : Path × ℝ => p.1 (projIcc a b hab p.2)) :=
    continuous_fst.eval ((show Continuous (projIcc a b hab) from continuous_projIcc).comp continuous_snd)
  have cf : Continuous (Function.uncurry f) := (beta_continuous π₀ h₂ η).comp (continuous_snd.prodMk cq)
  have m := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=f) cf b (R t).val).measurable
  exact (((ContinuousMap.measurable_eval (R t)).sub (ContinuousMap.measurable_eval ⟨b,hab,le_rfl⟩)).add m).const_smul ((sqrt (2*η))⁻¹)

theorem driverFromPath_physical (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η) (hab : a≤b) (w : Ω) (t : I) :
    driverFromPath π₀ (memLp_prior_of_nn_moment π₀ hm) η hab (reverseSolutionPath π₀ hD hm ep.le hab w) t=
      increment π₀ hD hm ep.le hab w (reversedClock hab t) ⟨b,hab,le_rfl⟩ := by
  let X := reverseSolutionPath π₀ hD hm ep.le hab w
  let R := reversedClock hab t
  let e : Icc a b := ⟨b,hab,le_rfl⟩
  let g := fun r => backwardDrift π₀ η r (forcingExtension hab X r)
  have back := physical_backward_increment π₀ hD hm ep.le hab w R e
  have eq : (∫ r in R.val..b,g r)=∫ r in R.val..b,(-η) • forcingExtension hab X r-(1-η) • posteriorMean π₀ r (forcingExtension hab X r) := by
    dsimp only [g];simp_rw [backward_drift_score]
  change X R-X e=sqrt (2*η) • increment π₀ hD hm ep.le hab w R e + _ at back
  rw [←eq] at back
  change (sqrt (2*η))⁻¹ • ((X R-X e)+∫ r in b..R.val,g r)=_
  rw [back,intervalIntegral.integral_symm (a:=b),neg_add_cancel_right,smul_smul,inv_mul_cancel₀ (sqrt_pos.mpr (show 0<2*η by positivity)).ne',one_smul]

def observedDriver (π₀ : Measure E) [IsProbabilityMeasure π₀] (η : ℝ) (hab : a≤b)
    (n : ℕ) (x : Fin (2^n+1)→E) : E × C(I,E) :=
  (x (Fin.last (2^n)),persistenceBernstein (2^n) (fun i => recoverNode π₀ η hab n i x))

theorem observedDriver_measurable (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η : ℝ) (hab : a≤b) (n : ℕ) : Measurable (observedDriver π₀ η hab n) := by
  apply (measurable_pi_apply _).prodMk
  apply ContinuousMap.measurable_iff_eval.mpr;intro t
  change Measurable (fun x => ∑ i : Fin (2^n+1),bernstein (2^n) i t • recoverNode π₀ η hab n i x)
  exact Finset.measurable_fun_sum _ fun i _ => (recoverNode_measurable π₀ h₂ η hab n i).const_smul (bernstein (2^n) i t)

private theorem approx_nodes (x : C(I,E)) (y : (n : ℕ)→Fin (2^n+1)→E)
    (bound : ∀ ε>0,∀ᶠ n in atTop,∀ i,‖y n i-x (bernstein.z i)‖<ε) :
    Tendsto (fun n => persistenceBernstein (2^n) (y n)) atTop (𝓝 x) := by
  have lim := (bernsteinApproximation_uniform x).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℕ)))
  apply Metric.tendsto_nhds.mpr;intro ε he
  filter_upwards [bound (ε/2) (half_pos he),Metric.tendsto_nhds.mp lim (ε/2) (half_pos he)] with n hn dn
  have eq : bernsteinApproximation (2^n) x=persistenceBernstein (2^n) (fun i => x (bernstein.z i)) := by
    ext t : 1;exact bernsteinApproximation.apply _ _ _
  have d := persistenceBernstein_le (2^n) _ _ (half_pos he).le (fun i => (hn i).le)
  apply (dist_triangle _ (bernsteinApproximation (2^n) x) _).trans_lt
  have dd : dist (persistenceBernstein (2^n) (y n)) (bernsteinApproximation (2^n) x)≤ε/2 := by rw [dist_eq_norm,eq];exact d
  change dist (bernsteinApproximation (2^n) x) x < ε/2 at dn
  linarith

theorem joint_driver_law (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η) (hab : a<b) :
    let X := reverseSolutionPath π₀ hD hm ep.le hab.le
    let R := driverFromPath π₀ (memLp_prior_of_nn_moment π₀ hm) η hab.le
    let e : Icc a b := ⟨b,hab.le,le_rfl⟩
    ((outputLaw π₀ a).prod (vectorPathLaw hab.le ι)).map (fun w => (X w e,R (X w))) =
      (outputLaw π₀ b).prod ((vectorPathLaw hab.le ι).map (centeredWiener hab.le)) := by
  intro X R e
  let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
  let Q := (outputLaw π₀ b).prod (vectorPathLaw hab.le ι)
  let h₂ := memLp_prior_of_nn_moment π₀ hm
  have mx := measurable_reverseSolutionPath π₀ hD hm ep.le hab.le
  have obs := nodal_limit_law π₀ hD hm ep hab (observedDriver π₀ η hab.le)
    (observedDriver_measurable π₀ h₂ η hab.le) (fun w => (X w e,R (X w))) (fun w : Ω => (w.1,centeredWiener hab.le w.2))
    (((ContinuousMap.measurable_eval e).comp mx).prodMk ((driverFromPath_measurable π₀ h₂ η hab.le).comp mx))
    (measurable_fst.prodMk ((centeredWiener_measurable hab.le).comp measurable_snd))
  have eq := obs (fun w => by
    apply Filter.Tendsto.prodMk_nhds
    · apply Metric.tendsto_nhds.mpr;intro ε he
      filter_upwards [physical_nodes_uniform π₀ hD hm ep.le hab.le w he] with n hn
      have last : node hab.le n (2^n)=e := by ext;simp [node,e]
      simpa only [observedDriver,forwardNodes,Fin.val_last,X,dist_eq_norm,last] using hn (2^n) le_rfl
    · apply approx_nodes (R (X w));intro ε he
      filter_upwards [recover_forward_uniform π₀ hD hm ep hab.le w he] with n hn
      intro i
      change ‖_ - driverFromPath π₀ h₂ η hab.le (X w) (bernstein.z i)‖<ε
      rw [driverFromPath_physical π₀ hD hm ep hab.le w, reversedClock_at_node]
      exact hn i i.is_le) (fun w => by
    apply Filter.Tendsto.prodMk_nhds
    · simp [reversedNodes,gaussianEuler]
    · apply approx_nodes (centeredWiener hab.le w.2);intro ε he
      filter_upwards with n
      intro i
      rw [recover_reversedNodes π₀ ep hab.le n i i.is_le w]
      have zero : node hab.le n 0=⟨a,le_rfl,hab.le⟩ := by ext;simp [node]
      change ‖_-(w.2 (elapsedClock hab.le (bernstein.z i))-w.2 ⟨a,le_rfl,hab.le⟩)‖<ε
      rwa [clock_at_node,zero,sub_self,norm_zero])
  apply eq.trans
  simpa only [Measure.map_id,Prod.map_def,id_eq] using (Measure.map_prod_map (outputLaw π₀ b) (vectorPathLaw hab.le ι)
    (measurable_id (α:=E)) (centeredWiener_measurable (ι:=ι) hab.le)).symm

end SqrtDiffusion.November.CorrectedDriver
