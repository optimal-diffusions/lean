import SqrtDiffusion.November.PersistenceControlledPrefix

open MeasureTheory ProbabilityTheory Set Real Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι

theorem window_controlled_loss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → E) (L : Ω → ℝ) (mY : Measurable Y) (mL : Measurable L) {a V p : ℝ}
    (h : WindowControlledPrefix μ Y L a V) (hp : 0≤p) (budget : (1+2*p)*V≤1)
    (φ : E → ℝ≥0∞) (mφ : Measurable φ) (cap : ∀ x,φ x≤1) :
    (∫⁻ w,φ (Y w) ∂μ) ≤ windowExp 1*(∫⁻ g,φ (sqrt a • g) ∂stdGaussian E)+windowExp (-p) := by
  let D := fun w => windowExp (-(L w))
  have mD : Measurable D := by dsimp [D,windowExp];fun_prop
  let G := μ.withDensity D
  have : IsProbabilityMeasure G := ⟨by
    rw [show G univ = ∫⁻ w,D w ∂μ by simp [G,withDensity_apply]]
    simpa only [mul_one,lintegral_const,measure_univ] using h.1 (fun _ => 1) measurable_const⟩
  have inv w : D w*windowExp (L w)=1 := by dsimp [D];rw [←windowExp_add,neg_add_cancel];simp [windowExp]
  have bound : WindowInnovationBound G μ V := by
    refine ⟨L,mL,?_,h.2⟩
    intro f mf
    rw [show G=μ.withDensity D from rfl,lintegral_withDensity_eq_lintegral_mul _ mD (by unfold windowExp;fun_prop)]
    simp only [Pi.mul_apply,←mul_assoc,inv,one_mul]
  have b := window_innovation_loss G μ bound hp budget (φ ∘ Y) (mφ.comp mY) (fun w => cap _)
  rw [show G=μ.withDensity D from rfl,lintegral_withDensity_eq_lintegral_mul _ mD (mφ.comp mY)] at b
  exact b.trans_eq (by change windowExp 1*(∫⁻ w,windowExp (-(L w))*φ (Y w) ∂μ)+_=_
                       rw [h.1 φ mφ])

/-- A normalized fresh vector increment is independent of every full-prefix
observable, including ancillary initial information. -/
theorem window_brownian_fresh {a b : ℝ} (hab : a≤b) (μ : Measure U) [IsProbabilityMeasure μ]
    {s t : Icc a b} (st : s<t) {F : Type*} [MeasurableSpace F]
    (X : U × VectorPath a b ι → F) (mX : Measurable[brownianHistoryFiltration hab s] X) :
    let g := fun w : U × VectorPath a b ι => (sqrt (t.val-s.val))⁻¹ • (w.2 t-w.2 s)
    IndepFun X g (μ.prod (vectorPathLaw hab ι)) ∧
    (μ.prod (vectorPathLaw hab ι)).map g=stdGaussian E := by
  intro g
  let time : Icc s.val b := ⟨t.val,st.le,t.2.2⟩
  let F := fun w : VectorPath s.val b ι => (sqrt (t.val-s.val))⁻¹ • w time
  have mF : Measurable F := (ContinuousMap.measurable_eval time).const_smul ((sqrt (t.val-s.val))⁻¹)
  have eq : g=F ∘ futureObservation s := rfl
  rw [eq]
  refine ⟨(indepFun_history_measurable_future hab μ s X mX).comp measurable_id mF,?_⟩
  rw [←Measure.map_map mF (measurable_futureObservation s),brownianHistory_future_law]
  have eq' : F=(fun y : E => (sqrt (t.val-s.val))⁻¹ • y) ∘ (fun w => w time) := rfl
  rw [eq',←Measure.map_map (by fun_prop) (ContinuousMap.measurable_eval _),window_brownian_eval,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have nn : sqrt (t.val-s.val)≠0 := (sqrt_pos.mpr (sub_pos.mpr st)).ne'
  simp [Function.comp_def,time,smul_smul,nn]

/-- Cumulative likelihood ledger for left-predictable controls. -/
def windowLedger {Ω : Type*} (v g : ℕ → Ω → E) : ℕ → Ω → ℝ
  | 0,_ => 0
  | j+1,w => windowLedger v g j w + (inner ℝ (v j w) (g j w)+‖v j w‖^2/2)

/-- Predictable controls may use the entire Brownian past between grid
sites, so they can be sampled from the true controlled trajectory. -/
theorem window_brownian_controlled_grid {b : ℝ} (hb : 0≤b) (μ : Measure U) [IsProbabilityMeasure μ]
    (n : ℕ) (t : ℕ → Icc 0 b) (zero : (t 0).val=0) (inc : Monotone t)
    (strict : ∀ j<n,t j<t (j+1))
    (v : ℕ → U × VectorPath 0 b ι → E)
    (mv : ∀ j,Measurable[brownianHistoryFiltration hb (t j)] (v j))
    (cost : ℕ → ℝ) (cap : ∀ j<n,∀ w,‖v j w‖^2≤cost j) :
    let P := μ.prod (vectorPathLaw hb ι)
    let wgt := fun j => sqrt ((t (j+1)).val-(t j).val)
    let g := fun j (w : U × VectorPath 0 b ι) => (wgt j)⁻¹ • (w.2 (t (j+1))-w.2 (t j))
    let Y := fun j (w : U × VectorPath 0 b ι) => w.2 (t j)-w.2 (t 0)+∑ i∈Finset.range j,wgt i • v i w
    WindowControlledPrefix P (Y n) (windowLedger v g n) (t n).val (∑ j∈Finset.range n,cost j) := by
  intro P wgt g Y
  let F := brownianHistoryFiltration (H:=U) (ι:=ι) hb
  have mg (i j : ℕ) (ij : i+1≤j) : Measurable[F (t j)] (g i) :=
    ((measurable_brownianValue_at hb (inc ij)).sub
      (measurable_brownianValue_at hb (inc (Nat.le_of_succ_le ij)))).const_smul ((wgt i)⁻¹)
  have mY (j : ℕ) : Measurable[F (t j)] (Y j) := by
    apply Measurable.add ((measurable_brownianValue_at hb le_rfl).sub (measurable_brownianValue_at hb (inc (Nat.zero_le j))))
    exact Finset.measurable_fun_sum _ (fun i hi => ((mv i).mono (F.mono (inc (Nat.le_of_lt (Finset.mem_range.mp hi)))) le_rfl).const_smul (wgt i))
  have mL (j : ℕ) : Measurable[F (t j)] (windowLedger v g j) := by
    induction j with
    | zero => exact measurable_const
    | succ j ih =>
      let : MeasurableSpace (U × VectorPath 0 b ι) := F (t (j+1))
      have m := (mv j).mono (F.mono (inc (Nat.le_succ j))) le_rfl
      exact (ih.mono (F.mono (inc (Nat.le_succ j))) le_rfl).add
        ((m.inner (𝕜:=ℝ) (mg j (j+1) le_rfl)).add ((m.norm.pow_const 2).div_const 2))
  have H (j : ℕ) (hj : j≤n) : WindowControlledPrefix P (Y j) (windowLedger v g j) (t j).val (∑ i∈Finset.range j,cost i) := by
    induction j with
    | zero => simpa [Y,windowLedger,zero] using (window_controlled_zero (ι:=ι) P)
    | succ j ih =>
      have jn : j<n := hj
      have pos : 0<wgt j := sqrt_pos.mpr (sub_pos.mpr (strict j jn))
      obtain ⟨ind,law⟩ := window_brownian_fresh hb μ (strict j jn) _ ((mY j).prodMk ((mL j).prodMk (mv j)))
      have step := window_controlled_extend P (Y j) (v j) (g j) (windowLedger v g j)
        ((mY j).mono (F.le _) le_rfl) ((mL j).mono (F.le _) le_rfl) ((mv j).mono (F.le _) le_rfl)
        ((mg j (j+1) le_rfl).mono (F.le _) le_rfl) law ind (t j).2.1 (sub_nonneg.mpr (inc (Nat.le_succ j)))
        (cap j jn) (ih (Nat.le_of_succ_le hj))
      have ns : Y (j+1)=fun w => Y j w+wgt j • (g j w+v j w) := by
        funext w;dsimp only [Y,g];rw [Finset.sum_range_succ,smul_add,smul_smul,mul_inv_cancel₀ pos.ne',one_smul];abel
      rw [ns,Finset.sum_range_succ]
      simpa only [add_sub_cancel,wgt,windowLedger] using step
  exact H n le_rfl

end SqrtDiffusion.November
