import SqrtDiffusion.November.PrefixMartingaleClock

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι Ω : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem dynkin_clock_prefix {a b : ℝ} (hab : a≤b) (F : Icc a b → Ω → ℝ) (ω : Ω)
    (hc : Continuous (fun u ↦ F u ω)) (hp : ∀ u, 0≤F u ω) (rate q : ℝ) (hr : 0≤rate) (t : Icc a b) :
    (∫ x in a..t.val, intervalZero (prefixOccupationSpeed F rate q) x ω) =
      exp (min (rate*progressiveOccupation F t ω) (2*q))-exp (min 0 (2*q)) := by
  let f := fun x ↦ F (projIcc a b hab x) ω
  let g := fun v ↦ f (a+v)
  have cf : Continuous f := hc.comp continuous_projIcc
  have g0 : ∀ u,0≤g u := fun _ ↦ hp _
  have eq (k : Icc a b) : f k.val=F k ω := by simp [f]
  have conv := occupationSpeed_prefix g (cf.comp (continuous_const.add continuous_id)) g0 rate q hr 0 (t.val-a)
  have hstep : (∫ v in 0..t.val-a, occupationSpeed g rate q v) =
      ∫ v in 0..t.val-a, intervalZero (prefixOccupationSpeed F rate q) (a+v) ω := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (sub_nonneg.mpr t.2.1)] at hv
    have on : a+v ∈ Icc a b := ⟨by linarith [hv.1],by linarith [hv.2,t.2.2]⟩
    have e := prefixOccupationSpeed_elapsed F ω f eq rate q ⟨a+v,on⟩
    simpa only [g,intervalZero,on,dite_true,add_sub_cancel_left] using e
  rw [hstep,intervalIntegral.integral_comp_add_left (fun x ↦ intervalZero (prefixOccupationSpeed F rate q) x ω) a,add_zero,add_sub_cancel] at conv
  rw [conv,show occupationWeight g rate q (t.val-a)=_ from occupationWeight_elapsed f a t.val rate q]
  have p : (∫ x in a..t.val, f x)=progressiveOccupation F t ω := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le t.2.1] at hx
    have on : x ∈ Icc a b := ⟨hx.1,hx.2.trans t.2.2⟩
    simpa only [intervalZero,on,dite_true] using eq ⟨x,on⟩
  simp only [p,occupationWeight,intervalIntegral.integral_same,mul_zero]

private theorem transform_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a t : ℝ) (hat : a≤t) (m W : Ω → ℝ) (w : ℝ → Ω → ℝ) (X : ℝ × Ω → ℝ) (W0 : ℝ)
    (im : Integrable m P) (em : (∫ ω, m ω ∂P)=0)
    (inc : ∀ ω, (∫ u in a..t, w u ω)=W ω-W0)
    (ix : Integrable X ((volume.restrict (Ioc a t)).prod P))
    (iy : Integrable (fun p : ℝ × Ω ↦ w p.1 p.2*m p.2) ((volume.restrict (Ioc a t)).prod P))
    (cancel : (∫ p, X p ∂(volume.restrict (Ioc a t)).prod P)=∫ p : ℝ × Ω, w p.1 p.2*m p.2 ∂(volume.restrict (Ioc a t)).prod P) :
    let R := fun ω ↦ W ω*m ω-∫ u in a..t, X (u,ω)
    Integrable R P ∧ (∫ ω, R ω ∂P)=0 := by
  intro R
  let T := volume.restrict (Ioc a t)
  let Y := fun p : ℝ × Ω ↦ w p.1 p.2*m p.2
  have path : R = fun ω ↦ W0*m ω+(∫ u, Y (u,ω) ∂T)-(∫ u, X (u,ω) ∂T) := by
    funext ω
    have e := inc ω
    rw [intervalIntegral.integral_of_le hat] at e
    change (∫ u, w u ω ∂T)=W ω-W0 at e
    dsimp only [R,Y]
    rw [intervalIntegral.integral_of_le hat,integral_mul_const,e]
    ring
  have base := im.const_mul W0
  have xx : Integrable (fun ω ↦ ∫ u, X (u,ω) ∂T) P := ix.integral_prod_right
  have yy : Integrable (fun ω ↦ ∫ u, Y (u,ω) ∂T) P := iy.integral_prod_right
  rw [path]
  refine ⟨(base.add yy).sub xx,?_⟩
  rw [integral_sub (f := fun ω ↦ W0*m ω+∫ u, Y (u,ω) ∂T) (g := fun ω ↦ ∫ u, X (u,ω) ∂T)
    (base.add yy) xx,integral_add (f := fun ω ↦ W0*m ω) (g := fun ω ↦ ∫ u, Y (u,ω) ∂T) base yy,
    integral_const_mul,em,mul_zero,zero_add,←integral_prod_symm Y iy,←integral_prod_symm X ix]
  exact sub_eq_zero.mpr cancel.symm

private theorem centered_mean {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Preorder I]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration I mΩ) (M : I → Ω → ℝ)
    (hM : Martingale M ℱ P) (i t : I) (hit : i≤t) (h0 : ∀ ω, M i ω=0) :
    (∫ ω, M t ω ∂P)=0 := by
  have h := hM.setIntegral_eq hit MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  exact h.symm.trans ((integral_congr_ae (ae_of_all P h0)).trans (integral_zero _ _))

private theorem continuous_curve_covariance (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    {a b : ℝ} (z : Icc a b → E) (hz : Continuous z) :
    Continuous (fun t : Icc a b ↦ sqrt (covarianceEnergy π₀ t (z t))) := by
  let m := fun t : Icc a b ↦ (t.val,z t)
  have c : Continuous m := continuous_subtype_val.prodMk hz
  exact Continuous.comp (g := fun p : ℝ × E ↦ sqrt (covarianceEnergy π₀ p.1 p.2))
    (f := m) (occupation_continuous_F π₀ h₂) c

/-- Zero expectation of the actual finite-variation transform of the physical
centered martingale on each deterministic prefix, with its integrability. -/
theorem reverse_occupation_transform_mean_zero (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab)
    (ε s : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) (rate q : ℝ) (hr : 0≤rate) (t : Icc a b) :
    let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let M := reverseDynkinProcess π₀ hD hm hη hab (id : E → E) V (occupationGenerator π₀ η ε s)
    let Z := reverseHistoryValue π₀ hD hm hη hab (id : E → E)
    let F := fun (u : Icc a b) ω ↦ sqrt (covarianceEnergy π₀ u (Z u ω))
    let W := fun u ω ↦ exp (min (rate*progressiveOccupation F u ω) (2*q))
    let w := prefixOccupationSpeed F rate q
    let R := fun ω ↦ W t ω*M t ω-∫ u in a..t.val, intervalZero w u ω * intervalZero M u ω
    Integrable R P ∧ (∫ ω, R ω ∂P)=0 := by
  intro V P M Z F W w R
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  let W0 := exp (min 0 (2*q))
  let X := fun p : ℝ × (E × VectorPath a b ι) ↦ intervalZero w p.1 p.2 * intervalZero M p.1 p.2
  obtain ⟨iX,iY,eq⟩ := reverse_occupation_clock_compensation π₀ hD hm hη hab marg ε s hs hε hprec rate q t
  have ma : Martingale M (brownianHistoryFiltration hab) P := (reverse_occupation_dynkin_martingale π₀ hD hm hη hab marg ε s hs hε hprec).1
  have m0 (ω : E × VectorPath a b ι) : M i ω=0 := by simp only [M,i,reverseDynkinProcess,dynkinIncrement,sub_self,intervalIntegral.integral_same]
  have em := centered_mean P (brownianHistoryFiltration hab) M ma i t t.2.1 m0
  have cf (ω : E × VectorPath a b ι) : Continuous (fun u : Icc a b ↦ F u ω) := by
    dsimp only [F]
    exact continuous_curve_covariance π₀ (memLp_prior_of_nn_moment π₀ hm) (fun u ↦ Z u ω)
      (continuous_reverseHistoryValue π₀ hD hm hη hab id ω)
  exact transform_expectation P a t.val t.2.1 (M t) (W t) (intervalZero w) X W0 (ma.integrable t) em
    (fun ω ↦ dynkin_clock_prefix hab F ω (cf ω) (fun _ ↦ sqrt_nonneg _) rate q hr t) iX iY eq

end SqrtDiffusion.November.SamePathPrefix
