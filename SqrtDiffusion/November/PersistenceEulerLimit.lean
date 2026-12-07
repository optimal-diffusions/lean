import SqrtDiffusion.November.PersistenceFirstOverflow

open MeasureTheory ProbabilityTheory Real Set Filter Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι

def persistenceEuler (f : ℝ → E → E) (T : ℝ) (w : ℝ → E) (n : ℕ) : ℕ → E
  | 0 => w 0
  | j+1 => let t := dyadicMeshPoint 0 T n
           persistenceEuler f T w n j + (w (t (j+1))-w (t j)) +
             dyadicMeshWidth 0 T n • f (t j) (persistenceEuler f T w n j)

private theorem local_quadrature {g : ℝ → E} (cg : Continuous g) {a b ε : ℝ} (ab : a≤b)
    (osc : ∀ t∈Icc a b,‖g t-g a‖≤ε) :
    ‖(b-a) • g a-(∫ t in a..b,g t)‖≤ε*(b-a) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f:=fun t => g a-g t) (C:=ε) (fun t ht => by
      rw [uIoc_of_le ab] at ht;rw [norm_sub_rev];exact osc t ⟨ht.1.le,ht.2⟩)
  rw [intervalIntegral.integral_sub (intervalIntegrable_const) (cg.intervalIntegrable _ _),
    intervalIntegral.integral_const,abs_of_nonneg (sub_nonneg.mpr ab)] at h
  exact h

/-- A discrete Gronwall estimate up to the first unit deviation. -/
theorem persistenceEuler_bootstrap {N : ℕ} {d K ε : ℝ} (hd : 0≤d) (hk : 0≤K) (he : 0≤ε)
    (e : ℕ → ℝ) (start : e 0=0) (small : (N:ℝ)*d*ε*exp (K*((N:ℝ)*d))≤1)
    (step : ∀ j<N,e j≤1 → e (j+1)≤(1+d*K)*e j+d*ε) :
    ∀ j≤N,e j≤(j:ℝ)*d*ε*exp (K*((j:ℝ)*d)) := by
  intro j
  induction j with
  | zero => simp [start]
  | succ j ih =>
    intro h
    have jN : j<N := h
    have a := ih jN.le
    have bound : (j:ℝ)*d*ε*exp (K*((j:ℝ)*d))≤(N:ℝ)*d*ε*exp (K*((N:ℝ)*d)) := by
      gcongr
    have st := step j jN (a.trans (bound.trans small))
    apply st.trans
    have pos : 0≤1+d*K := by positivity
    have e0 := add_one_le_exp (K*d)
    have e1 : 1≤exp (K*(((j:ℝ)+1)*d)) := one_le_exp (by positivity)
    have main : (1+d*K)*( (j:ℝ)*d*ε*exp (K*((j:ℝ)*d)))≤
        (j:ℝ)*d*ε*exp (K*(((j:ℝ)+1)*d)) := by
      rw [show K*(((j:ℝ)+1)*d)=K*d+K*((j:ℝ)*d) by ring,exp_add]
      nlinarith only [mul_le_mul_of_nonneg_right e0 (show 0≤(j:ℝ)*d*ε*exp (K*((j:ℝ)*d)) by positivity)]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left a pos,main,mul_le_mul_of_nonneg_left e1 (mul_nonneg hd he)]

/-- Pathwise uniform convergence at all dyadic nodes for every continuous
driver. Local spatial Lipschitz control suffices. -/
theorem persistenceEuler_uniform {f : ℝ → E → E} {T : ℝ} (ht : 0≤T) (hf : PersistenceField f T)
    (w : Path T) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop,∀ j≤2^n,
      ‖persistenceEuler f T (forcingExtension ht w) n j-
        forcingExtension ht (persistenceSolve ht hf w) (dyadicMeshPoint 0 T n j)‖<ε := by
  let X := persistenceSolve ht hf w
  let W := forcingExtension ht w
  let Z := forcingExtension ht X
  let g := fun r => f r (Z r)
  have cg : Continuous g := hf.continuous.comp (continuous_id.prodMk Z.continuous)
  obtain ⟨K,lip⟩ := hf.localLip (‖X‖+1)
  let B := (T+1)*exp ((K:ℝ)*T)
  have b0 : 0<B := by dsimp [B];positivity
  let tol := min ε 1/(2*B)
  have pos : 0<tol := div_pos (lt_min he zero_lt_one) (by positivity)
  have room : T*tol*exp ((K:ℝ)*T)<min ε 1 := by
    have h : B*tol = min ε 1/2 := by dsimp [tol];field_simp
    have d : T*exp ((K:ℝ)*T)≤B := by dsimp [B];linarith [exp_pos ((K:ℝ)*T)]
    nlinarith only [mul_le_mul_of_nonneg_right d pos.le,h,lt_min he zero_lt_one]
  obtain ⟨δ,hδ,mod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Icc 0 T) cg.continuousOn) tol pos
  filter_upwards [(tendsto_dyadicMeshWidth 0 T).eventually (gt_mem_nhds hδ)] with n hn
  let t := dyadicMeshPoint 0 T n
  let d := dyadicMeshWidth 0 T n
  let y := persistenceEuler f T W n
  let e := fun j => ‖y j-Z (t j)‖
  have hd : 0≤d := by dsimp [d,dyadicMeshWidth];positivity
  have width (j) : t (j+1)-t j=d := dyadicMeshPoint_succ_sub _ _ _ _
  have last : ((2^n:ℕ):ℝ)*d=T := by dsimp [d,dyadicMeshWidth];push_cast;field_simp;ring
  have sol r (hr : r∈Icc 0 T) : Z r=W r+∫ v in (0:ℝ)..r,g v := by
    dsimp only [Z,W,g]
    rw [forcingExtension_of_mem ht X hr,forcingExtension_of_mem ht w hr]
    exact persistenceSolve_equation ht hf w ⟨r,hr⟩
  have start : e 0=0 := by
    dsimp [e,y,persistenceEuler,t];simp [sol 0 ⟨le_rfl,ht⟩]
  have step (j) (hj : j<2^n) (good : e j≤1) : e (j+1)≤(1+d*K)*e j+d*tol := by
    have a := dyadicMeshPoint_mem ht n j hj.le
    have b := dyadicMeshPoint_mem ht n (j+1) hj
    have ab := monotone_dyadicMeshPoint ht n (Nat.le_succ j)
    have zb : Z (t j)∈Metric.closedBall 0 (‖X‖+1) := by
      rw [Metric.mem_closedBall,dist_zero_right];linarith [forcingExtension_norm_le ht X (t j)]
    have yb : y j∈Metric.closedBall 0 (‖X‖+1) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      have h := dist_triangle (y j) (Z (t j)) (0:E)
      rw [dist_zero_right,dist_zero_right,dist_eq_norm] at h
      dsimp [e] at good
      linarith [forcingExtension_norm_le ht X (t j),norm_sub_rev (Z (t j)) (y j)]
    have sp := lipschitzOnWith_iff_norm_sub_le.mp (lip (t j) a) yb zb
    have q := local_quadrature cg ab (ε:=tol) (fun r hr => by
      have mem : r∈Icc 0 T := ⟨a.1.trans hr.1,hr.2.trans b.2⟩
      apply le_of_lt
      change dist (g r) (g (t j))<tol
      apply mod _ mem _ a
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]
      linarith [width j,hr.2])
    change ‖(t (j+1)-t j) • g (t j)-_‖≤_ at q
    rw [width j] at q
    have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cg.intervalIntegrable 0 (t j)) (cg.intervalIntegrable (t j) (t (j+1)))
    have eq : y (j+1)-Z (t (j+1))=(y j-Z (t j))+d • (f (t j) (y j)-g (t j))+
        (d • g (t j)-(∫ r in t j..t (j+1),g r)) := by
      change y j+(W (t (j+1))-W (t j))+d • f (t j) (y j)-_=_
      rw [sol _ b,sol _ a,←add,smul_sub];abel
    change ‖y (j+1)-Z (t (j+1))‖≤_
    rw [eq]
    apply (norm_add_le _ _).trans
    have h := norm_add_le (y j-Z (t j)) (d • (f (t j) (y j)-g (t j)))
    rw [norm_smul,Real.norm_of_nonneg hd] at h
    change ‖f (t j) (y j)-g (t j)‖≤K*e j at sp
    change _≤(1+d*K)*‖y j-Z (t j)‖+d*tol
    dsimp [e] at sp
    nlinarith only [h,q,mul_le_mul_of_nonneg_left sp hd]
  have gr := persistenceEuler_bootstrap hd K.coe_nonneg pos.le e start (N:=2^n)
    (by rw [last];exact room.le.trans (min_le_right _ _)) step
  intro j hj
  have h : (j:ℝ)*d≤T := by rw [←last];gcongr
  apply (gr j hj).trans_lt
  apply lt_of_le_of_lt _ (room.trans_le (min_le_left _ _))
  gcongr

end SqrtDiffusion.November
