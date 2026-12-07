import SqrtDiffusion.November.PersistenceSynchronous

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal NNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem windowClip_variational {R : ℝ} (_hR : 0≤R) (x y : E) (hy : ‖y‖≤R) :
    inner ℝ (x-windowClip R x) (y-windowClip R x) ≤ 0 := by
  by_cases hx : x=0
  · simp [hx,windowClip]
  have nx := norm_pos_iff.mpr hx
  by_cases hr : ‖x‖≤R
  · simp [windowClip,min_eq_left ((one_le_div nx).mpr hr)]
  let a := R/‖x‖
  have ha : a≤1 := (div_le_one nx).mpr (le_of_not_ge hr)
  have px : windowClip R x=a • x := by simp only [windowClip,min_eq_right ha,a]
  rw [px,show x-a • x=(1-a) • x by rw [sub_smul,one_smul],real_inner_smul_left]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have eq : a*‖x‖=R := div_mul_cancel₀ _ nx.ne'
  have bound := (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy nx.le)
  nlinarith only [bound,congrArg (·*‖x‖) eq]

theorem lipschitz_windowClip {R : ℝ} (hR : 0≤R) : LipschitzWith 1 (windowClip R : E → E) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  let p := windowClip R x
  let q := windowClip R y
  have a := windowClip_variational hR x q ((windowClip_norm hR y).trans_le (min_le_left _ _))
  have b := windowClip_variational hR y p ((windowClip_norm hR x).trans_le (min_le_left _ _))
  change inner ℝ (x-p) (q-p)≤0 at a
  change inner ℝ (y-q) (p-q)≤0 at b
  have e : inner ℝ (x-y) (p-q)=inner ℝ (x-p) (p-q)-inner ℝ (y-q) (p-q)+‖p-q‖^2 := by
    conv_lhs => rw [show x-y=((x-p)-(y-q))+(p-q) by abel]
    rw [inner_add_left,inner_sub_left,real_inner_self_eq_norm_sq]
  rw [show q-p= -(p-q) by abel,inner_neg_right] at a
  have h := real_inner_le_norm (x-y) (p-q)
  rw [e] at h
  change ‖p-q‖≤(1:ℝ≥0)*‖x-y‖
  simp only [NNReal.coe_one,one_mul]
  nlinarith only [a,b,h,sq_nonneg (‖p-q‖-‖x-y‖),norm_nonneg (x-y),norm_nonneg (p-q)]

def persistencePhysicalDrift (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R : ℝ) (hH : 0≤H) (z : E)
    (t : ℝ) (x : E) :=
  persistenceForce π₀ hD hm s H η hH z t-η • x+persistenceClipField π₀ hD hm s H η R hH z t x

theorem persistencePhysicalDrift_regular (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η R T : ℝ)
    (hH : 0≤H) (hR : 0≤R) (z : E) :
    let b := persistencePhysicalDrift π₀ hD hm s H η R hH z
    Continuous (Function.uncurry b) ∧
    (∀ M : ℝ, ∃ K : ℝ≥0,∀ t∈Icc 0 T,LipschitzOnWith K (b t) (Metric.closedBall 0 M)) ∧
    (∃ A C : ℝ,0≤A ∧ 0≤C ∧ ∀ t∈Icc 0 T,∀ x,‖b t x‖≤A+C*‖x‖) := by
  intro b
  let F := persistenceForce π₀ hD hm s H η hH z
  have cF := continuous_persistenceForce π₀ hD hm s H η hH z
  have cp := (contDiff_posteriorMean_joint π₀).continuous
  have joint : Continuous (fun q : ℝ × E => posteriorMean π₀ (s+q.1) q.2) :=
    cp.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  refine ⟨((cF.comp continuous_fst).sub (continuous_snd.const_smul η)).add
    ((continuous_windowClip hR).comp ((joint.const_smul (1+η)).sub (cF.comp continuous_fst))),?_,?_⟩
  · intro M
    obtain ⟨K,hK⟩ := exists_reverseDrift_uniform_lipschitz π₀ (memLp_prior_of_nn_moment π₀ hm) 0 s (s+T) M
    refine ⟨‖η‖₊ + ‖1+η‖₊*K,fun t ht => lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    have m := lipschitzOnWith_iff_norm_sub_le.mp (hK (s+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩) hx hy
    simp only [reverseDrift,add_zero,one_smul,zero_smul,sub_zero] at m
    let g := fun q : E => (1+η) • posteriorMean π₀ (s+t) q-F t
    have clip := lipschitzWith_iff_norm_sub_le.mp (lipschitz_windowClip (ι:=ι) hR) (g x) (g y)
    simp only [NNReal.coe_one,one_mul,g,sub_sub_sub_cancel_right,←smul_sub,norm_smul] at clip
    change ‖(F t-η • x+windowClip R (g x))-(F t-η • y+windowClip R (g y))‖≤_
    rw [show (F t-η • x+windowClip R (g x))-(F t-η • y+windowClip R (g y))=
        η • (y-x)+(windowClip R (g x)-windowClip R (g y)) by rw [smul_sub];abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_sub_rev y x]
    push_cast
    nlinarith only [clip,mul_le_mul_of_nonneg_left m (norm_nonneg (1+η))]
  · obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image (cF.norm.continuousOn (s:=Icc 0 T))
    refine ⟨max A 0+R,|η|,by positivity,abs_nonneg _,?_⟩
    intro t ht x
    have a := (hA ⟨t,ht,rfl⟩).trans (le_max_left A 0)
    have cap := (windowClip_norm hR ((1+η) • posteriorMean π₀ (s+t) x-F t)).trans_le (min_le_left _ _)
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) cap).trans
    rw [norm_smul,Real.norm_eq_abs]
    linarith

end SqrtDiffusion.November
