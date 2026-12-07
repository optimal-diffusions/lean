import SqrtDiffusion.November.PersistencePhysicalQuadrature

open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
set_option maxHeartbeats 1400000
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι

def physicalNoiseFunctional (η T : ℝ) (w : ℝ → E) :=
  exp (η*T) • w T-w 0-η • ∫ t in (0:ℝ)..T,exp (η*t) • w t

theorem physical_gaussian_control_open {η T R p : ℝ} (he : 0<η) (hT : 0<T) (hp : 0≤p) (_hR : 0≤R)
    (μ : Measure U) [IsProbabilityMeasure μ] (f : ℝ → U × VectorPath 0 T ι → E)
    (mf : ∀ t : Icc 0 T,Measurable[brownianHistoryFiltration hT.le t] (f t))
    (cap : ∀ t∈Icc 0 T,∀ w,‖f t w‖≤R)
    (cont : ∀ w,Continuous (fun t => f t w))
    (budget : (1+2*p)*(T*R^2/(2*η))≤1) (A : Set E) (op : IsOpen A) :
    let P := μ.prod (vectorPathLaw hT.le ι)
    let φ := A.indicator (fun _ => (1:ℝ≥0∞))
    let B := fun (w : U × VectorPath 0 T ι) => forcingIncrement hT.le w.2
    (∫⁻ w,φ (sqrt (2*η) • physicalNoiseFunctional η T (B w)+∫ t in (0:ℝ)..T,exp (η*t) • f t w) ∂P)≤
      windowExp 1*(∫⁻ g,φ (sqrt (guideClock η T) • g) ∂stdGaussian E)+windowExp (-p) := by
  intro P φ B
  let σ := sqrt (2*η)
  have sp : 0<σ := sqrt_pos.mpr (by positivity)
  have sq : σ^2=2*η := sq_sqrt (by positivity)
  let u n j : Icc 0 T := ⟨dyadicMeshPoint 0 T n (min j (2^n)),dyadicMeshPoint_mem hT.le _ _ (min_le_right _ _)⟩
  let width := dyadicMeshWidth 0 T
  have wd n : 0<width n := by dsimp [width,dyadicMeshWidth];positivity
  let k n := sqrt ((exp (2*η*width n)-1)/width n)
  have kn n : 0≤k n := sqrt_nonneg _
  have ks n : (k n)^2=(exp (2*η*width n)-1)/width n := sq_sqrt (div_nonneg
    (sub_nonneg.mpr (one_le_exp (mul_nonneg (by positivity) (wd n).le))) (wd n).le)
  have kt : Tendsto k atTop (𝓝 σ) := continuous_sqrt.continuousAt.tendsto.comp (physical_exp_slope (2*η) hT)
  let a n j := guideClock η (u n j).val
  have inc n : Monotone (u n) := fun _ _ hj => monotone_dyadicMeshPoint hT.le n (min_le_min_right _ hj)
  have a0 n : a n 0=0 := by simp [a,u,guideClock]
  have fin n : a n (2^n)=guideClock η T := by simp [a,u]
  have step n j (hj : j<2^n) : (u n (j+1)).val-(u n j).val=width n := by
    simp only [u,min_eq_left hj.le,min_eq_left (Nat.succ_le_of_lt hj),dyadicMeshPoint_succ_sub,width]
  have lt n j (hj : j<2^n) : u n j<u n (j+1) := (show (u n j).val<(u n (j+1)).val from sub_pos.mp ((step n j hj).trans_gt (wd n)))
  have scl n j (hj : j<2^n) : sqrt (a n (j+1)-a n j)=exp (η*(u n j).val)*k n*sqrt (width n) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (mul_nonneg (exp_pos _).le (kn n)) (sqrt_nonneg _))).mp
    rw [sq_sqrt (sub_nonneg.mpr (guideClock_mono he.le (inc n (Nat.le_succ j)))),mul_pow,mul_pow,ks,sq_sqrt (wd n).le]
    have d : (u n (j+1)).val=(u n j).val+width n := by linarith only [step n j hj]
    dsimp [a,guideClock]
    rw [d,show 2*(η*((u n j).val+width n))=2*(η*(u n j).val)+2*η*width n by ring,exp_add,
      show 2*(η*(u n j).val)=η*(u n j).val+η*(u n j).val by ring,exp_add]
    field_simp [(wd n).ne']
    ring
  let v n j (w : U × VectorPath 0 T ι) := (sqrt (width n)/σ) • f (u n j) w
  have mv n j : Measurable[brownianHistoryFiltration hT.le (u n j)] (v n j) :=
    (mf (u n j)).const_smul (sqrt (width n)/σ)
  let cost n := width n*R^2/(2*η)
  have cb n j (_ : j<2^n) w : ‖v n j w‖^2≤cost n := by
    dsimp [v,cost];rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,sq,sq_sqrt (wd n).le]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cap _ (u n j).2 w) 2) (wd n).le) (by positivity)
  have sc n : (∑ _j∈Finset.range (2^n),cost n)=T*R^2/(2*η) := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    dsimp [cost,width,dyadicMeshWidth];field_simp;simp
  let J n (w : U × VectorPath 0 T ι) := ∑ j∈Finset.range (2^n), width n •
    (exp (η*(u n j).val) • f (u n j) w)
  let N n (w : U × VectorPath 0 T ι) := ∑ j∈Finset.range (2^n),exp (η*(u n j).val) • (w.2 (u n (j+1))-w.2 (u n j))
  let Y n (w : U × VectorPath 0 T ι) := k n • N n w+(k n/σ) • J n w
  have mY n : Measurable (Y n) := by
    have mw j : Measurable (fun w : U × VectorPath 0 T ι => w.2 (u n j)) := (ContinuousMap.measurable_eval _).comp measurable_snd
    have mN : Measurable (N n) := Finset.measurable_fun_sum _ (fun j _ => ((mw (j+1)).sub (mw j)).const_smul (exp (η*(u n j).val)))
    have mJ : Measurable (J n) := Finset.measurable_fun_sum _ (fun j _ =>
      (((mf (u n j)).mono ((brownianHistoryFiltration _).le _) le_rfl).const_smul (exp (η*(u n j).val))).const_smul (width n))
    exact (mN.const_smul (k n)).add (mJ.const_smul (k n/σ))
  refine window_open_fatou P Y mY _ (Eventually.of_forall fun w => ?_) A op (fun n => ?_)
  · have eqN n : N n w=physicalWeightedNoise η T (B w) n := by
      apply Finset.sum_congr rfl;intro j hj
      have l := Finset.mem_range.mp hj
      have u1 := dyadicMeshPoint_mem hT.le n j l.le
      have u2 := dyadicMeshPoint_mem hT.le n (j+1) (Nat.succ_le_of_lt l)
      simp only [u,min_eq_left l.le,min_eq_left (Nat.succ_le_of_lt l),B,forcingIncrement_apply,forcingExtension_of_mem _ _ u1,forcingExtension_of_mem _ _ u2]
      congr 1
      abel
    have eqJ n : J n w=∑ j∈Finset.range (2^n),width n •
        (exp (η*dyadicMeshPoint 0 T n j) • f (dyadicMeshPoint 0 T n j) w) := by
      apply Finset.sum_congr rfl;intro j hj
      simp only [u,min_eq_left (Finset.mem_range.mp hj).le]
    simp only [Y,eqN,eqJ]
    have cw : Continuous (fun t => exp (η*t) • f t w) := by fun_prop (disch := exact cont w)
    simpa only [div_self sp.ne',one_smul,width,σ,physicalNoiseFunctional] using
      (kt.smul (physicalWeightedNoise_tendsto η hT (B w) (B w).continuous)).add
        ((kt.div_const σ).smul (window_vector_riemann cw hT.le))
  · have mφ : Measurable φ := measurable_const.indicator op.measurableSet
    have bφ x : φ x≤1 := by
      classical
      by_cases h : x∈A <;> simp [φ,h]
    have bd := physical_weighted_grid_loss hT.le μ (2^n) (u n) (inc n) (lt n) (a n) (a0 n)
      ((guideClock_mono he.le).comp (inc n)) (v n) (mv n) (fun _ => cost n) (cb n) hp
      (by rwa [sc]) φ mφ bφ
    dsimp only at bd
    rw [fin] at bd
    convert bd using 2
    funext w
    apply congrArg φ
    dsimp only [Y,N,J]
    rw [Finset.smul_sum,Finset.smul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j hj
    rw [scl n j (Finset.mem_range.mp hj),step n j (Finset.mem_range.mp hj)]
    dsimp only [v];rw [smul_add]
    simp only [smul_smul]
    have sn := (sqrt_pos.mpr (wd n)).ne'
    have sh := sq_sqrt (wd n).le
    congr 1 <;> congr 1 <;> field_simp
    simp [sh]

end SqrtDiffusion.November
