import SqrtDiffusion.November.PersistenceBrownianControl
import SqrtDiffusion.November.PersistenceEndpointLimit
import SqrtDiffusion.Diffusion.DyadicRiemann

open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι

theorem window_vector_riemann {f : ℝ → E} (hf : Continuous f) {T : ℝ} (hT : 0≤T) :
    Tendsto (fun n => ∑ j∈Finset.range (2^n),dyadicMeshWidth 0 T n • f (dyadicMeshPoint 0 T n j))
      atTop (𝓝 (∫ t in (0:ℝ)..T,f t)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  let q := PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι => ℝ) i
  have h := tendsto_dyadicLeftRiemannSum (q.continuous.comp hf) hT
  change Tendsto (fun n => q (∑ j∈Finset.range (2^n),dyadicMeshWidth 0 T n • f (dyadicMeshPoint 0 T n j))) atTop (𝓝 (q (∫ t in (0:ℝ)..T,f t)))
  change Tendsto (fun n => dyadicMeshWidth 0 T n*(∑ j∈Finset.range (2^n),q (f (dyadicMeshPoint 0 T n j)))) atTop (𝓝 (∫ t in (0:ℝ)..T,q (f t))) at h
  simpa only [Function.comp_apply,Finset.mul_sum,map_sum,map_smul,
    smul_eq_mul,q.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)] using h

/-- An open endpoint event passes to a pathwise limit; no boundary mass or
control of the log likelihood limit is required. -/
theorem window_open_fatou {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → E) (mY : ∀ n,Measurable (Y n)) (X : Ω → E)
    (conv : ∀ᵐ w ∂μ,Tendsto (fun n => Y n w) atTop (𝓝 (X w)))
    (A : Set E) (op : IsOpen A) {B : ℝ≥0∞}
    (bd : ∀ n,(∫⁻ w,A.indicator (fun _ => (1:ℝ≥0∞)) (Y n w) ∂μ)≤B) :
    (∫⁻ w,A.indicator (fun _ => (1:ℝ≥0∞)) (X w) ∂μ)≤B := by
  classical
  let φ := A.indicator (fun _ => (1:ℝ≥0∞))
  have mf : Measurable φ := measurable_const.indicator op.measurableSet
  calc
    _ ≤ ∫⁻ w,liminf (fun n => φ (Y n w)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [conv] with w hw
      by_cases hx : X w∈A
      · rw [indicator_of_mem hx]
        apply le_liminf_of_le (by isBoundedDefault)
        filter_upwards [hw.eventually (op.mem_nhds hx)] with n hn
        change Y n w∈A at hn
        simp [φ,hn]
      · simp [hx]
    _ ≤ liminf (fun n => ∫⁻ w,φ (Y n w) ∂μ) atTop := lintegral_liminf_le (fun n => mf.comp (mY n))
    _ ≤ B := liminf_le_of_frequently_le' (Eventually.of_forall bd).frequently

/-- A finite clock grid with arbitrary adapted physical controls, evaluated
on the original Brownian path rather than on a discretized feedback history. -/
theorem window_clock_grid_loss {b : ℝ} (hb : 0≤b) (μ : Measure U) [IsProbabilityMeasure μ]
    (n : ℕ) (t : ℕ → Icc 0 b) (zero : (t 0).val=0) (inc : Monotone t)
    (strict : ∀ j<n,t j<t (j+1)) (v : ℕ → U × VectorPath 0 b ι → E)
    (mv : ∀ j,Measurable[brownianHistoryFiltration hb (t j)] (v j))
    (cost : ℕ → ℝ) (cap : ∀ j<n,∀ w,‖v j w‖^2≤cost j)
    {p : ℝ} (hp : 0≤p) (budget : (1+2*p)*(∑ j∈Finset.range n,cost j)≤1)
    (φ : E → ℝ≥0∞) (mφ : Measurable φ) (hφ : ∀ x,φ x≤1) :
    let P := μ.prod (vectorPathLaw hb ι)
    let wgt := fun j => sqrt ((t (j+1)).val-(t j).val)
    let Y := fun w : U × VectorPath 0 b ι => w.2 (t n)-w.2 (t 0)+∑ i∈Finset.range n,wgt i • v i w
    (∫⁻ w,φ (Y w) ∂P) ≤ windowExp 1*(∫⁻ g,φ (sqrt (t n).val • g) ∂stdGaussian E)+windowExp (-p) := by
  intro P wgt Y
  let g := fun j (w : U × VectorPath 0 b ι) => (wgt j)⁻¹ • (w.2 (t (j+1))-w.2 (t j))
  have meas j : Measurable (v j) := (mv j).mono ((brownianHistoryFiltration hb).le _) le_rfl
  have mw j : Measurable (fun w : U × VectorPath 0 b ι => w.2 (t j)) := (ContinuousMap.measurable_eval _).comp measurable_snd
  have mg j : Measurable (g j) := ((mw (j+1)).sub (mw j)).const_smul ((wgt j)⁻¹)
  have mY : Measurable Y := by
    apply Measurable.add ((mw n).sub (mw 0))
    exact Finset.measurable_fun_sum _ (fun i _ => (meas i).const_smul (wgt i))
  have mL (j : ℕ) : Measurable (windowLedger v g j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih => exact ih.add (((meas j).inner (𝕜:=ℝ) (mg j)).add (((meas j).norm.pow_const 2).div_const 2))
  exact window_controlled_loss P Y _ mY (mL n)
    (window_brownian_controlled_grid hb μ n t zero inc strict v mv cost cap) hp budget φ mφ hφ

/-- An elapsed physical time encoded on the Gaussian guide's variance clock. -/
def windowClockTime {η T : ℝ} (he : 0≤η) (t : Icc 0 T) : Icc 0 (guideClock η T) :=
  ⟨guideClock η t.val,guideClock_nonneg he t.2.1,guideClock_mono he t.2.2⟩

/-- Continuous adapted bounded drift comparison at an open endpoint event.
The controls use the entire past, and no law convergence is a premise. -/
theorem window_clock_integral_open {η T R p : ℝ} (he : 0<η) (hT : 0<T) (hp : 0≤p)
    (μ : Measure U) [IsProbabilityMeasure μ]
    (f : ℝ → U × VectorPath 0 (guideClock η T) ι → E)
    (mf : ∀ t : Icc 0 T,Measurable[brownianHistoryFiltration (guideClock_nonneg he.le hT.le)
      (windowClockTime he.le t)] (f t))
    (cap : ∀ t∈Icc 0 T,∀ w,‖f t w‖≤R)
    (cont : ∀ᵐ w ∂μ.prod (vectorPathLaw (guideClock_nonneg he.le hT.le) ι),Continuous (fun t => f t w))
    (budget : (1+2*p)*(T*R^2/(2*η))≤1) (A : Set E) (op : IsOpen A) :
    let zero : Icc 0 T := ⟨0,le_rfl,hT.le⟩
    let last : Icc 0 T := ⟨T,hT.le,le_rfl⟩
    let P := μ.prod (vectorPathLaw (guideClock_nonneg he.le hT.le) ι)
    let base := fun w : U × VectorPath 0 (guideClock η T) ι =>
      w.2 (windowClockTime he.le last)-w.2 (windowClockTime he.le zero)
    let φ := A.indicator (fun _ => (1:ℝ≥0∞))
    (∫⁻ w,φ (base w+∫ t in (0:ℝ)..T,exp (η*t) • f t w) ∂P)≤
      windowExp 1*(∫⁻ g,φ (sqrt (guideClock η T) • g) ∂stdGaussian E)+windowExp (-p) := by
  intro zero last P base φ
  let u (n j : ℕ) : Icc 0 T := ⟨dyadicMeshPoint 0 T n (min j (2^n)),dyadicMeshPoint_mem hT.le _ _ (min_le_right _ _)⟩
  let t n j := windowClockTime he.le (u n j)
  have u0 n : u n 0=zero := Subtype.ext (by simp [u,zero])
  have uT n : u n (2^n)=last := Subtype.ext (by simp [u,last])
  let width n := dyadicMeshWidth 0 T n
  let v n j (w : U × VectorPath 0 (guideClock η T) ι) := persistenceCellShift η (u n j).val (width n) (f (u n j) w)
  have mv n j : Measurable[brownianHistoryFiltration (guideClock_nonneg he.le hT.le) (t n j)] (v n j) :=
    (mf (u n j)).const_smul (exp (η*(u n j).val)*width n/sqrt (guideClock η ((u n j).val+width n)-guideClock η (u n j).val))
  have step n j (hj : j<2^n) : (u n (j+1)).val-(u n j).val=width n := by
    simp only [u,min_eq_left hj.le,min_eq_left (Nat.succ_le_of_lt hj),dyadicMeshPoint_succ_sub,width]
  have wpos n : 0<width n := by dsimp [width,dyadicMeshWidth];positivity
  have strict n j (hj : j<2^n) : t n j<t n (j+1) := by
    change exp (2*(η*(u n j).val))-1<exp (2*(η*(u n (j+1)).val))-1
    have hu := step n j hj
    have ww := wpos n
    have pos : (u n j).val<(u n (j+1)).val := by linarith only [hu,ww]
    exact sub_lt_sub_right (exp_lt_exp.mpr (by linarith only [mul_lt_mul_of_pos_left pos he])) 1
  have inc n : Monotone (t n) := fun _ _ hj => guideClock_mono he.le
    (monotone_dyadicMeshPoint hT.le n (min_le_min_right _ hj))
  let cost n := width n*R^2/(2*η)
  have normb n j (_ : j<2^n) w : ‖v n j w‖^2≤cost n :=
    persistenceCellShift_energy he (wpos n).le _ (cap _ (u n j).2 w)
  have sumcost n : (∑ _j∈Finset.range (2^n),cost n)=T*R^2/(2*η) := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    dsimp [cost,width,dyadicMeshWidth]
    field_simp
    simp
  let Y n (w : U × VectorPath 0 (guideClock η T) ι) :=
    base w+∑ j∈Finset.range (2^n),width n • (exp (η*(u n j).val) • f (u n j) w)
  have mb : Measurable base :=
    ((ContinuousMap.measurable_eval _).comp measurable_snd).sub ((ContinuousMap.measurable_eval _).comp measurable_snd)
  have mY n : Measurable (Y n) := mb.add (Finset.measurable_fun_sum _ fun j _ =>
    (((mf (u n j)).mono ((brownianHistoryFiltration _).le _) le_rfl ).const_smul (exp (η*(u n j).val))).const_smul (width n))
  have eqY n w : Y n w=base w+∑ j∈Finset.range (2^n),width n • (exp (η*dyadicMeshPoint 0 T n j) • f (dyadicMeshPoint 0 T n j) w) := by
    apply congrArg (base w+·);apply Finset.sum_congr rfl
    intro j hj
    simp only [u,min_eq_left (Finset.mem_range.mp hj).le]
  refine window_open_fatou P Y mY _ ?_ A op ?_
  · filter_upwards [cont] with w hw
    simp_rw [eqY]
    exact tendsto_const_nhds.add (window_vector_riemann (by fun_prop : Continuous (fun t => exp (η*t) • f t w)) hT.le)
  · intro n
    have mφ : Measurable φ := measurable_const.indicator op.measurableSet
    have bφ x : φ x≤1 := by
      classical
      by_cases hx : x∈A <;> simp [φ,hx]
    have bd := window_clock_grid_loss (guideClock_nonneg he.le hT.le) μ (2^n) (t n)
      (by change guideClock η (u n 0).val=0;rw [u0];simp [zero,guideClock]) (inc n)
      (strict n) (v n) (mv n) (fun _ => cost n) (normb n) hp (by rwa [sumcost]) φ mφ bφ
    have eqCell j (hj : j<2^n) w : sqrt ((t n (j+1)).val-(t n j).val) • v n j w =
        width n • (exp (η*(u n j).val) • f (u n j) w) := by
      have de : (u n j).val+width n=(u n (j+1)).val := by linarith only [step n j hj]
      have ne : sqrt ((t n (j+1)).val-(t n j).val)≠0 := (sqrt_pos.mpr (sub_pos.mpr (strict n j hj))).ne'
      dsimp only [v,persistenceCellShift];rw [de,smul_smul,smul_smul]
      congr 1
      change sqrt ((t n (j+1)).val-(t n j).val)*(exp (η*(u n j).val)*width n/sqrt ((t n (j+1)).val-(t n j).val))=_
      field_simp

    dsimp only at bd
    simp_rw [show ∀ w,(∑ i∈Finset.range (2^n),sqrt ((t n (i+1)).val-(t n i).val) • v n i w)=
      ∑ i∈Finset.range (2^n),width n • (exp (η*(u n i).val) • f (u n i) w) from
      fun w => Finset.sum_congr rfl (fun j hj => eqCell j (Finset.mem_range.mp hj) w)] at bd
    simpa only [Y,base,t,u0,uT,windowClockTime,last,zero] using bd

end SqrtDiffusion.November
