import SqrtDiffusion.November.PersistencePhysicalPathLaw

open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
set_option maxHeartbeats 1400000
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι

/-- Fresh increments are on the physical Brownian clock. Their deterministic
weights may follow a different variance clock. -/
theorem physical_weighted_grid_loss {T : ℝ} (hT : 0≤T) (μ : Measure U) [IsProbabilityMeasure μ]
    (n : ℕ) (t : ℕ → Icc 0 T) (inc : Monotone t) (strict : ∀ j<n,t j<t (j+1))
    (a : ℕ → ℝ) (a0 : a 0=0) (ma : Monotone a)
    (v : ℕ → U × VectorPath 0 T ι → E)
    (mv : ∀ j,Measurable[brownianHistoryFiltration hT (t j)] (v j))
    (c : ℕ → ℝ) (cap : ∀ j<n,∀ w,‖v j w‖^2≤c j) {p : ℝ} (hp : 0≤p)
    (budget : (1+2*p)*(∑ j∈Finset.range n,c j)≤1)
    (φ : E → ℝ≥0∞) (mφ : Measurable φ) (hφ : ∀ x,φ x≤1) :
    let P := μ.prod (vectorPathLaw hT ι)
    let g := fun j (w : U × VectorPath 0 T ι) => (sqrt ((t (j+1)).val-(t j).val))⁻¹ • (w.2 (t (j+1))-w.2 (t j))
    let Y := fun j (w : U × VectorPath 0 T ι) => ∑ i∈Finset.range j,sqrt (a (i+1)-a i) • (g i w+v i w)
    (∫⁻ w,φ (Y n w) ∂P) ≤ windowExp 1*(∫⁻ g,φ (sqrt (a n) • g) ∂stdGaussian E)+windowExp (-p) := by
  intro P g Y
  let F := brownianHistoryFiltration (H:=U) (ι:=ι) hT
  have mg (i j : ℕ) (ij : i+1≤j) : Measurable[F (t j)] (g i) :=
    ((measurable_brownianValue_at hT (inc ij)).sub (measurable_brownianValue_at hT (inc (Nat.le_of_succ_le ij)))).const_smul
      ((sqrt ((t (i+1)).val-(t i).val))⁻¹)
  have mY j : Measurable[F (t j)] (Y j) := by
    apply Finset.measurable_fun_sum
    intro i hi
    have lt := Finset.mem_range.mp hi
    exact ((mg i j (Nat.succ_le_of_lt lt)).add ((mv i).mono (F.mono (inc lt.le)) le_rfl)).const_smul (sqrt (a (i+1)-a i))
  have mL j : Measurable[F (t j)] (windowLedger v g j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      let : MeasurableSpace (U × VectorPath 0 T ι) := F (t (j+1))
      have m := (mv j).mono (F.mono (inc (Nat.le_succ j))) le_rfl
      exact (ih.mono (F.mono (inc (Nat.le_succ j))) le_rfl).add
        ((m.inner (𝕜:=ℝ) (mg j (j+1) le_rfl)).add ((m.norm.pow_const 2).div_const 2))
  have H j (hj : j≤n) : WindowControlledPrefix P (Y j) (windowLedger v g j) (a j) (∑ i∈Finset.range j,c i) := by
    induction j with
    | zero => simpa [Y,windowLedger,a0] using (window_controlled_zero (ι:=ι) P)
    | succ j ih =>
      have jn : j<n := hj
      obtain ⟨ind,law⟩ := window_brownian_fresh hT μ (strict j jn) _ ((mY j).prodMk ((mL j).prodMk (mv j)))
      have s := window_controlled_extend P (Y j) (v j) (g j) (windowLedger v g j)
        ((mY j).mono (F.le _) le_rfl) ((mL j).mono (F.le _) le_rfl) ((mv j).mono (F.le _) le_rfl)
        ((mg j (j+1) le_rfl).mono (F.le _) le_rfl) law ind
        (by simpa only [a0] using ma (Nat.zero_le j)) (sub_nonneg.mpr (ma (Nat.le_succ j)))
        (cap j jn) (ih (Nat.le_of_succ_le hj))
      simpa only [Y,Finset.sum_range_succ,add_sub_cancel,windowLedger] using s
  exact window_controlled_loss P _ _ ((mY n).mono (F.le _) le_rfl) ((mL n).mono (F.le _) le_rfl)
    (H n le_rfl) hp budget φ mφ hφ

theorem physical_exp_slope (k : ℝ) {T : ℝ} (hT : 0<T) :
    Tendsto (fun n => (exp (k*dyadicMeshWidth 0 T n)-1)/dyadicMeshWidth 0 T n) atTop (𝓝 k) := by
  have d : HasDerivAt (fun t : ℝ => exp (k*t)) k 0 := by simpa using ((hasDerivAt_id (0:ℝ)).const_mul k).exp
  have tend : Tendsto (dyadicMeshWidth 0 T) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_dyadicMeshWidth _ _,Eventually.of_forall fun n => by
      have : 0<dyadicMeshWidth 0 T n := by unfold dyadicMeshWidth;positivity
      exact this.ne'⟩
  simpa [Function.comp_def,slope_def_field] using d.tendsto_slope.comp tend

def physicalWeightedNoise (k T : ℝ) (w : ℝ → E) (n : ℕ) :=
  ∑ j∈Finset.range (2^n), exp (k*dyadicMeshPoint 0 T n j) • (w (dyadicMeshPoint 0 T n (j+1))-w (dyadicMeshPoint 0 T n j))

/-- Summation by parts identifies the integrating-factor Brownian sum pathwise,
without requiring a stochastic integral on an unbounded diffusion. -/
theorem physicalWeightedNoise_tendsto (k : ℝ) {T : ℝ} (hT : 0<T) (w : ℝ → E) (cw : Continuous w) :
    Tendsto (physicalWeightedNoise k T w) atTop
      (𝓝 (exp (k*T) • w T - w 0 - k • ∫ t in (0:ℝ)..T,exp (k*t) • w t)) := by
  let width := dyadicMeshWidth 0 T
  let u := dyadicMeshPoint 0 T
  let a := fun n j => exp (k*u n j)
  let J := fun n => ∑ j∈Finset.range (2^n),width n • (a n j • w (u n j))
  have riem : Tendsto J atTop (𝓝 (∫ t in (0:ℝ)..T,exp (k*t) • w t)) := window_vector_riemann (by fun_prop) hT.le
  have eq n : physicalWeightedNoise k T w n= exp (-(k*width n)) •
      (exp (k*T) • w T-w 0-((exp (k*width n)-1)/width n) • J n) := by
    have d0 : width n≠0 := (show 0<width n by dsimp [width,dyadicMeshWidth];positivity).ne'
    have step j : a n (j+1)=exp (k*width n)*a n j := by
      have d := dyadicMeshPoint_succ_sub 0 T n j
      dsimp [a,u,width];rw [show dyadicMeshPoint 0 T n (j+1)=dyadicMeshWidth 0 T n+dyadicMeshPoint 0 T n j by linarith,mul_add,exp_add]
    have sum N : exp (k*width n) • (∑ j∈Finset.range N,a n j • (w (u n (j+1))-w (u n j))) +
        ((exp (k*width n)-1)/width n) • (∑ j∈Finset.range N,width n • (a n j • w (u n j))) =
        a n N • w (u n N)-a n 0 • w (u n 0) := by
      induction N with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ,smul_add,smul_add]
        rw [show ∀ x y z v : E,(x+y)+(z+v)=(x+z)+(y+v) by intros;abel,ih,step j]
        simp only [smul_smul,smul_sub]
        rw [show ((exp (k*width n)-1)/width n)*(width n*a n j)=(exp (k*width n)-1)*a n j by field_simp]
        module
    have H := sum (2^n)
    change exp (k*width n) • physicalWeightedNoise k T w n + ((exp (k*width n)-1)/width n) • J n=_ at H
    simp only [a,u,dyadicMeshPoint_last,dyadicMeshPoint_zero,mul_zero,exp_zero,one_smul] at H
    rw [←eq_sub_of_add_eq H,exp_neg,inv_smul_smul₀ (exp_ne_zero _)]
  simp_rw [show physicalWeightedNoise k T w=fun n => _ from funext eq]
  have e : Tendsto (fun n => exp (-(k*width n))) atTop (𝓝 1) := by
    simpa [width,Function.comp_def] using (continuous_exp.continuousAt.tendsto.comp (((tendsto_const_nhds (x:=k)).mul (tendsto_dyadicMeshWidth 0 T)).neg))
  simpa only [one_smul] using e.smul (tendsto_const_nhds.sub ((physical_exp_slope k hT).smul riem))

end SqrtDiffusion.November
