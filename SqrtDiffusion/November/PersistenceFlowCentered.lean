import SqrtDiffusion.November.PersistenceFlowExponential

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem norm_sq_sub (x y : E) : ‖x-y‖^2≤2*(‖x‖^2+‖y‖^2) := by
  nlinarith only [(sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg x) (norm_nonneg y))).mpr (norm_sub_le x y),sq_nonneg (‖x‖-‖y‖)]

/-- Recenter a squared-norm exponential budget uniformly in the mean.
The exponent loses a factor of four and the logarithmic budget doubles. -/
theorem persistence_recenter_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E) (lp : MemLp X 2 μ) {γ K : ℝ} (hg : 0<γ)
    (hi : Integrable (fun t => exp (γ*‖X t‖^2)) μ) (hm : (∫ t,exp (γ*‖X t‖^2) ∂μ)≤exp K) :
    (∫ t,exp (γ/4*‖X t-(∫ y,X y ∂μ)‖^2) ∂μ)≤exp (2*K) := by
  let m := ∫ t,X t ∂μ
  have ns := norm_integral_le_integral_norm (μ:=μ) X
  have var := variance_nonneg (fun t => ‖X t‖) μ
  rw [variance_eq_sub lp.norm] at var
  have j : exp (γ*(∫ t,‖X t‖^2 ∂μ))≤exp K := by
    apply le_trans _ hm
    rw [←integral_const_mul]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (lp.norm.integrable_sq.const_mul _) hi
  have m2 : ‖m‖^2≤∫ t,‖X t‖^2 ∂μ := by
    change 0≤(∫ t,‖X t‖^2 ∂μ)-(∫ t,‖X t‖ ∂μ)^2 at var
    exact ((sq_le_sq₀ (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)).mpr ns).trans (sub_nonneg.mp var)
  have km : γ*‖m‖^2≤K := (mul_le_mul_of_nonneg_left m2 hg.le).trans (exp_le_exp.mp j)
  have K0 := (mul_nonneg hg.le (sq_nonneg ‖m‖)).trans km
  have pt t : exp (γ/4*‖X t-m‖^2)≤exp K*exp (γ*‖X t‖^2) := by
    rw [←exp_add];apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (norm_sq_sub (X t) m) hg.le,km,mul_nonneg hg.le (sq_nonneg ‖X t‖),K0]
  rw [two_mul,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [←integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) (hi.const_mul _) (ae_of_all _ pt)

/-- Centered squared-norm moment on the exact nominal trajectory. Only P1 at
the initial point and the k=0 displacement derivative supplied by P2 enter. -/
theorem persistence_exact_flow_centered_exp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H K τ₀ L cA Cd Cr Cf : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D) (hh : 0<H) (short : H≤1/128)
    (hK : 0≤K) (rP : ℕ) (z : E) (p1 : z∈startP1 π₀ s K) (p2 : z∈startP2 π₀ hD hm s H hh rP τ₀ L cA Cd Cr Cf)
    {v : ℝ} (hv : v∈Icc 0 H) :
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
    have sq := norm_sq_sub (V t) (-d)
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
  have dd := persistence_flow_displacement π₀ hD hm hh rP z p2 hv
  change ‖δ‖≤Cd*(cA*sqrt L)*v at dd
  have a0 : 0≤Cd*(cA*sqrt L) := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans dd) vp
  have mx := dd.trans (mul_le_mul_of_nonneg_left hv.2 a0)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) mx 2]

end SqrtDiffusion.November
