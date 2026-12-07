import SqrtDiffusion.November.PersistenceCappedLedger

open MeasureTheory ProbabilityTheory Real Set Filter Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι
local notation "Hist" => WindowHistory E

theorem persistenceEuler_occupation {T : ℝ} (ht : 0≤T) {f : ℝ → E → E} (hf : PersistenceField f T)
    (w : Path T) (h : ℝ → E → ℝ) (ch : Continuous (uncurry h)) :
    Tendsto (fun n => dyadicMeshWidth 0 T n*∑ j∈Finset.range (2^n),
        h (dyadicMeshPoint 0 T n j) (persistenceEuler f T (forcingExtension ht w) n j))
      atTop (𝓝 (∫ r in (0:ℝ)..T,h r (forcingExtension ht (persistenceSolve ht hf w) r))) := by
  let X := persistenceSolve ht hf w
  let Z := forcingExtension ht X
  let y := persistenceEuler f T (forcingExtension ht w)
  let t := dyadicMeshPoint 0 T
  let d := dyadicMeshWidth 0 T
  let g := fun r => h r (Z r)
  have cg : Continuous g := ch.comp (continuous_id.prodMk Z.continuous)
  have ri := tendsto_dyadicLeftRiemannSum cg ht
  have zero : Tendsto (fun n => d n*∑ j∈Finset.range (2^n),(h (t n j) (y n j)-g (t n j))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let tol := ε/(T+1)
    have pos : 0<tol := div_pos he (by linarith)
    let K := Icc (0:ℝ) T ×ˢ Metric.closedBall (0:E) (‖X‖+1)
    have compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous ch.continuousOn) tol pos
    filter_upwards [persistenceEuler_uniform ht hf w (lt_min hδ zero_lt_one)] with n hn
    have each j (hj : j∈Finset.range (2^n)) : ‖h (t n j) (y n j)-g (t n j)‖≤tol := by
      have jj := (Finset.mem_range.mp hj).le
      have nd := dyadicMeshPoint_mem ht n j jj
      have z0 := forcingExtension_norm_le ht X (t n j)
      have e : ‖y n j-Z (t n j)‖<min δ 1 := hn j jj
      have dist : dist (y n j) (Z (t n j))<min δ 1 := e
      have yy := dist_triangle (y n j) (Z (t n j)) (0:E)
      rw [dist_zero_right,dist_zero_right] at yy
      have m1 : (t n j,y n j)∈K := ⟨nd,by rw [Metric.mem_closedBall,dist_zero_right];linarith [dist.trans_le (min_le_right _ _)]⟩
      have m2 : (t n j,Z (t n j))∈K := ⟨nd,by rw [Metric.mem_closedBall,dist_zero_right];linarith⟩
      exact (mod _ m1 _ m2 (by rw [dist_prod_same_left];exact dist.trans_le (min_le_left _ _))).le
    have bd := (norm_sum_le (Finset.range (2^n)) (fun j => h (t n j) (y n j)-g (t n j))).trans (Finset.sum_le_sum each)
    have d0 : 0≤d n := by dsimp [d,dyadicMeshWidth];positivity
    have last : d n*((2^n:ℕ):ℝ)=T := by dsimp [d,dyadicMeshWidth];push_cast;field_simp;ring
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bd
    rw [dist_zero_right,norm_mul,Real.norm_of_nonneg d0]
    apply (mul_le_mul_of_nonneg_left bd d0).trans_lt
    rw [←mul_assoc,last]
    dsimp [tol]
    rw [mul_div_assoc',div_lt_iff₀ (by linarith : 0<T+1)]
    nlinarith
  have conv := zero.add ri
  simpa only [dyadicLeftRiemannSum,d,t,g,y,Z,X,Finset.sum_sub_distrib,mul_sub,sub_add_cancel,zero_add] using conv

omit [MeasurableSpace U] in
theorem persistenceObserved_energy {T : ℝ} (ht : 0<T) (a b : ℝ → E → E) (z : E) {σ : ℝ} (sp : 0<σ)
    (n j : ℕ) (hj : j≤2^n) (w : U × Path T) :
    let t := dyadicMeshPoint 0 T n
    let d := dyadicMeshWidth 0 T n
    let W := forcingExtension ht.le (persistenceNoisePath ht.le z σ w.2)
    let v := persistenceEulerShift a b t d (σ*sqrt d) z
    persistenceAccum v j (persistenceObserved (persistenceObsCell ht.le n) j w)=
      d*∑ i∈Finset.range j,‖a (t i) (persistenceEuler b T W n i)-b (t i) (persistenceEuler b T W n i)‖^2/σ^2 := by
  intro t d W v
  have pos : 0<d := by dsimp [d,dyadicMeshWidth];positivity
  have sq : (d/(σ*sqrt d))^2=d/σ^2 := by
    rw [div_pow,mul_pow,sq_sqrt pos.le];field_simp
  induction j with
  | zero => simp [persistenceAccum]
  | succ j ih =>
    have jj := Nat.le_of_succ_le hj
    change persistenceAccum v j (persistenceObserved (persistenceObsCell ht.le n) j w)+
      ‖v j (persistenceObserved (persistenceObsCell ht.le n) j w)‖^2=_
    rw [ih jj,Finset.sum_range_succ,mul_add]
    dsimp only [v,persistenceEulerShift]
    rw [persistenceObserved_state ht b z σ n j jj w,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq]
    dsimp only [W,t];ring

omit [MeasurableSpace U] in
theorem persistenceBudget_limit {T : ℝ} (ht : 0<T) {a b : ℝ → E → E} (ha : PersistenceField a T)
    (hb : PersistenceField b T) (z : E) {σ : ℝ} (sp : 0<σ) (w : U × Path T) :
    let W := persistenceNoisePath ht.le z σ w.2
    let X := forcingExtension ht.le (persistenceSolve ht.le hb W)
    let v n := persistenceEulerShift a b (dyadicMeshPoint 0 T n) (dyadicMeshWidth 0 T n) (σ*sqrt (dyadicMeshWidth 0 T n)) z
    Tendsto (fun n => persistenceBudget (v n) (2^n) (persistenceObserved (persistenceObsCell ht.le n) (2^n) w)) atTop
      (𝓝 (min 1 (∫ r in (0:ℝ)..T,‖a r (X r)-b r (X r)‖^2/σ^2))) := by
  intro W X v
  have h := persistenceEuler_occupation ht.le hb W (fun r x => ‖a r x-b r x‖^2/σ^2)
    (((ha.continuous.sub hb.continuous).norm.pow 2).div_const _)
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).min h
  convert lim using 1
  funext n
  exact congrArg (min 1) (persistenceObserved_energy ht a b z sp n (2^n) le_rfl w)

end SqrtDiffusion.November
