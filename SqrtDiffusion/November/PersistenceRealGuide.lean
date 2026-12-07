import SqrtDiffusion.November.PersistenceRealVelocity
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
def PersistenceRealGuide (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s h η V L : ℝ) (hh : 0≤h) (z : E) : Prop :=
  ∀ v∈Icc 0 ((1-η)*h), let x := startFlow π₀ hD hm s h hh z v
    ‖posteriorMean π₀ (s+v) x-exp v • posteriorMean π₀ s z‖≤V ∧
    sqrt (covarianceEnergy π₀ (s+v) x)≤L

theorem persistence_guide_lag {η r h : ℝ} (he : η∈Icc 0 1) (hr : r∈Icc 0 h) :
    (1-η)*r∈Icc 0 ((1-η)*h) := ⟨mul_nonneg (sub_nonneg.mpr he.2) hr.1,
      mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.mpr he.2)⟩

theorem persistence_real_displacement (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H A : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D) (hh : 0<H)
    (z : E)
    {v : ℝ} (hv : v∈Icc 0 H)
    (vel : ∀ t∈Icc 0 v,‖posteriorMean π₀ (s+t) (startFlow π₀ hD hm s H hh.le z t)-exp t • posteriorMean π₀ s z‖≤A) :
    ‖startFlow π₀ hD hm s H hh.le z v-z-(exp v-1) • posteriorMean π₀ s z‖≤A*v := by
  let Z := startFlow π₀ hD hm s H hh.le z
  let m := posteriorMean π₀ s z
  let f := fun t => Z t-z-(exp t-1) • m
  let f' := fun t => posteriorMean π₀ (s+t) (Z t)-exp t • m
  have deriv t (ht : t∈Icc 0 H) : HasDerivWithinAt f (f' t) (Icc 0 H) t :=
    ((startFlow_deriv π₀ hD hm s H hh.le z ht).sub_const z).sub
      (((hasDerivAt_exp t).sub_const 1).hasDerivWithinAt.smul_const m)
  have sub : Icc 0 v⊆Icc 0 H := Icc_subset_Icc_right hv.2
  have bound t (ht : t∈Icc 0 v) : ‖f' t‖≤A := vel t ht
  have Z0 : Z 0=z := by
    dsimp only [Z,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
    exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)
  have zero : f 0=0 := by simp [f,Z0]
  have est := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (deriv t (sub ht)).mono sub) bound (convex_Icc _ _)
    (show (0:ℝ)∈Icc 0 v from ⟨le_rfl,hv.1⟩) (right_mem_Icc.mpr hv.1)
  simpa only [zero,sub_zero,Real.norm_of_nonneg hv.1] using est

theorem persistence_real_centered_exp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H K L cA Cd : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D) (hh : 0<H) (short : H≤1/128)
    (hK : 0≤K) (z : E) (p1 : z∈startP1 π₀ s K)
    {v : ℝ} (hv : v∈Icc 0 H)
    (dd : ‖startFlow π₀ hD hm s H hh.le z v-z-(exp v-1) • posteriorMean π₀ s z‖≤Cd*(cA*sqrt L)*v) :
    let y := startFlow π₀ hD hm s H hh.le z v
    let V := posteriorFluctuation π₀ (s+v) y
    let μ := posterior π₀ (s+v) y
    Integrable (fun t => exp ((1/4096:ℝ)*‖V t‖^2)) μ ∧
      (∫ t,exp ((1/4096:ℝ)*‖V t‖^2) ∂μ)≤exp (4*K+128*(H*(Cd*(cA*sqrt L)))^2) := by
  intro y V μ
  refine ⟨persistence_centered_exp_integrable π₀ _ _ (by norm_num),?_⟩
  by_cases vz : v=0
  · subst v
    have y0 : y=z := by
      dsimp only [y,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
      exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)
    dsimp only [V,μ];rw [add_zero,y0]
    apply (startP1_nominal_moment π₀ p1 (by norm_num : (1/4096:ℝ)≤1/32)).2.trans
    apply exp_le_exp.mpr;nlinarith only [hK,sq_nonneg (H*(Cd*(cA*sqrt L)))]
  have vp := lt_of_le_of_ne hv.1 (Ne.symm vz)
  let b := exp v
  let m := posteriorMean π₀ s z
  let δ := y-z-(b-1) • m
  have ye : z+(b-1) • m+δ=y := by dsimp [δ];abel
  have raw := persistence_shifted_exp π₀ ⟨vp,hv.2.trans short⟩ z δ (b • m) p1
  dsimp only at raw
  change (∫ t,exp ((1/1024:ℝ)*‖exp (s+v) • t-b • m‖^2) ∂posterior π₀ (s+v) (z+(b-1) • m+δ))≤
    exp (2*K+64*‖δ‖^2+‖b • m-b • m‖^2/512) at raw
  rw [ye,sub_self,norm_zero] at raw
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero] at raw
  let X := fun t : E => exp (s+v) • t-b • m
  let d := posteriorMean π₀ (s+v) y-b • m
  have eq t : X t=V t-(-d) := by dsimp [X,V,d,posteriorFluctuation];abel
  have lp : MemLp V 2 μ := memLp_posteriorFluctuation π₀ (s+v) y 2
  have lx : MemLp X 2 μ := (lp.sub (memLp_const (-d))).ae_eq (ae_of_all _ (fun t => (eq t).symm))
  have i := persistence_centered_exp_integrable π₀ (s+v) y (le_rfl (a:=(1/32:ℝ)))
  have ix : Integrable (fun t => exp ((1/1024:ℝ)*‖X t‖^2)) μ := by
    apply (i.const_mul (exp (‖d‖^2/512))).mono' (by dsimp only [X];fun_prop)
    filter_upwards with t
    rw [Real.norm_of_nonneg (exp_pos _).le]
    change _≤exp (‖d‖^2/512)*exp ((1/32:ℝ)*‖V t‖^2)
    rw [←exp_add];apply exp_le_exp.mpr
    have sq : ‖V t-(-d)‖^2≤2*(‖V t‖^2+‖-d‖^2) := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (V t) (-d)) 2,sq_nonneg (‖V t‖-‖-d‖)]
    rw [←eq,norm_neg] at sq
    nlinarith only [sq,sq_nonneg ‖V t‖]
  have md : (∫ t,X t ∂μ)=d := by
    have iv := integral_posteriorFluctuation π₀ (s+v) y
    simp_rw [eq,sub_neg_eq_add]
    rw [integral_add (lp.integrable one_le_two) (integrable_const _),integral_const,probReal_univ,one_smul]
    change (∫ t,posteriorFluctuation π₀ (s+v) y t ∂posterior π₀ (s+v) y)+d=d
    rw [iv,zero_add]
  have est := persistence_recenter_exp μ X lx (by norm_num : 0<(1/1024:ℝ)) ix raw
  rw [md] at est
  have center t : X t-d=V t := by rw [eq];abel
  simp_rw [center] at est
  rw [show (1/1024:ℝ)/4=1/4096 by norm_num] at est
  apply est.trans
  apply exp_le_exp.mpr
  change ‖δ‖≤Cd*(cA*sqrt L)*v at dd
  have a0 : 0≤Cd*(cA*sqrt L) := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans dd) vp
  have mx := dd.trans (mul_le_mul_of_nonneg_left hv.2 a0)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) mx 2]
end SqrtDiffusion.November
