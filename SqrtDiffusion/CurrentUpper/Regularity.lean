import SqrtDiffusion.CurrentUpper.PosteriorTypical
import SqrtDiffusion.CurrentUpper.Consistency
import SqrtDiffusion.Predictor.NovemberCausalPaperControls
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Definition `def:regular` on the actual probability-flow ODE. Derivatives
at the right endpoint are within the physical interval. Existence of every
positive-time derivative is explicit, so totalized derivatives cannot
manufacture regularity. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Posterior
open scoped ENNReal
variable {ι : Type} [Fintype ι]

structure RegularPoint (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hh : 0 < h) (ell D lev Creg : ℝ) (z : EuclideanSpace ℝ ι) : Prop where
  good : SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp (16*D)
  derivatives : ∀ k : ℕ, ∀ t ∈ Ioc 0 h,
    DifferentiableWithinAt ℝ
      (iteratedDerivWithin k (exactCenteredVelocity prior hDprior hm
        (le_add_of_nonneg_right (a:=s) hh.le) z) (Icc 0 h)) (Icc 0 h) t
  covariance : ∀ t ∈ Ioc 0 h,
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+t)
      (exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z t))) ≤ Creg*lev
  first : ∀ t ∈ Ioc 0 h,
    ‖derivWithin (exactCenteredVelocity prior hDprior hm
      (le_add_of_nonneg_right (a:=s) hh.le) z) (Icc 0 h) t‖ ≤
      Creg*Real.sqrt lev*(ell*D+1/h)
  higher : ∀ k : ℕ, ∀ t ∈ Ioc 0 h,
    ‖iteratedDerivWithin k (exactCenteredVelocity prior hDprior hm
      (le_add_of_nonneg_right (a:=s) hh.le) z) (Icc 0 h) t‖ ≤
      Real.sqrt lev*(k.factorial : ℝ)*(Creg/t)^k

/-- Continuity and the exact zero velocity at the Euler starting point. -/
theorem exact_velocity_continuous_zero
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hh : 0 < h) (z : EuclideanSpace ℝ ι) :
    Continuous (exactCenteredVelocity prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z) ∧
    exactCenteredVelocity prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z 0 = 0 := by
  constructor
  · have hmean := SqrtDiffusion.Diffusion.continuous_posteriorMean_joint prior
      (SqrtDiffusion.Diffusion.memLp_prior_of_nn_moment prior hm)
    have hpath : Continuous (exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z) :=
      (SqrtDiffusion.Diffusion.forcingExtension _ _).continuous.comp (continuous_const.add continuous_id)
    exact (hmean.comp ((continuous_const.add continuous_id).prodMk hpath)).sub
      (Real.continuous_exp.smul continuous_const)
  · exact exactCenteredVelocity_zero prior hDprior hm _ z

/-- The P2 displacement derivative is precisely the derivative of the actual
centered velocity, for every order including zero. -/
theorem exact_velocity_iterated_derivative
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hh : 0 < h) (z : EuclideanSpace ℝ ι) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 h) :
    iteratedDerivWithin k (exactCenteredVelocity prior hDprior hm
      (le_add_of_nonneg_right (a:=s) hh.le) z) (Icc 0 h) t =
      iteratedDerivWithin (k+1) (exactCenteredDisplacement prior (s:=s) hDprior hm hh.le z)
        (Icc 0 h) t := by
  rw [iteratedDerivWithin_succ']
  exact iteratedDerivWithin_congr
    (fun _ ht => exactCenteredVelocity_eq_derivWithin prior hDprior hm hh z ht) ht

/-- All-order smoothness of the same displacement supplies genuine velocity
smoothness; no derivative callback is requested from the numerical scheme. -/
theorem exact_velocity_smooth_of_displacement
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hh : 0 < h) (z : EuclideanSpace ℝ ι)
    (hsmooth : ∀ n : ℕ, ContDiffOn ℝ n
      (exactCenteredDisplacement prior (s:=s) hDprior hm hh.le z) (Icc 0 h)) (n : ℕ) :
    ContDiffOn ℝ n (exactCenteredVelocity prior hDprior hm
      (le_add_of_nonneg_right (a:=s) hh.le) z) (Icc 0 h) := by
  exact ((hsmooth (n+1)).derivWithin (uniqueDiffOn_Icc hh) (by simp)).congr
    (fun _ ht => exactCenteredVelocity_eq_derivWithin prior hDprior hm hh z ht)

private theorem one_div_min_le_sum {h q : ℝ} (hh : 0 < h) (hq : 0 < q) :
    1/min h (1/q) ≤ 1/h+q := by
  rcases le_total h (1/q) with hs | hs
  · rw [min_eq_left hs]
    linarith
  · rw [min_eq_right hs,one_div_one_div]
    exact le_add_of_nonneg_left (by positivity)

/-- The exact P2 endpoint gives Definition `def:regular`. The amplitude
hypothesis `a ≤ 1` is essential for order zero and is kept explicitly. -/
theorem regular_of_exactFlowP2
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h ell D lev γ amp a Creg F : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hh : 0 < h) (hell : 0 < ell) (hD : 0 < D) (_hlev : 0 ≤ lev)
    (hγ : 0 < γ) (hamp : 0 < amp) (_ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hCγ : 1/γ ≤ Creg) (hCamp : 4*amp/γ ≤ Creg) (hF : F ≤ Creg*lev)
    (z : EuclideanSpace ℝ ι)
    (hgood : SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z ≤ Real.exp (16*D))
    (hsmooth : ∀ n : ℕ, ContDiffOn ℝ n
      (exactCenteredDisplacement prior (s:=s) hDprior hm hh.le z) (Icc 0 h))
    (p2 : ExactFlowP2 prior (s:=s) hDprior hm hh z γ (min h (1/(amp*ell*(4*D))))
      (a*Real.sqrt lev) F) : RegularPoint prior (s:=s) hDprior hm hh ell D lev Creg z := by
  let τ := min h (1/(amp*ell*(4*D)))
  have hq : 0 < amp*ell*(4*D) := by positivity
  have hτ : 0 < τ := lt_min hh (by positivity)
  have hC : 0 ≤ Creg := (by positivity : (0:ℝ) ≤ 1/γ).trans hCγ
  let v := exactCenteredVelocity prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z
  have hv : ∀ n : ℕ, ContDiffOn ℝ n v (Icc 0 h) :=
    exact_velocity_smooth_of_displacement prior hDprior hm hh z hsmooth
  have hp (t : ℝ) (ht : t ∈ Icc 0 h) (k : ℕ) :
      ‖iteratedDerivWithin k v (Icc 0 h) t‖ ≤
        (k.factorial : ℝ)*(a*Real.sqrt lev)/(γ*(t+τ))^k := by
    rw [exact_velocity_iterated_derivative prior hDprior hm hh z k ht]
    exact p2.derivWithin t ht k
  refine ⟨hgood,?_,?_,?_,?_⟩
  · intro k t ht
    exact (hv (k+1)).differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self k) (uniqueDiffOn_Icc hh) t
      ⟨ht.1.le,ht.2⟩
  · intro t ht
    have hmem : s+t ∈ Icc s (s+h) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he : exactElapsed prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z t =
        exactFlow prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z ⟨s+t,hmem⟩ :=
      SqrtDiffusion.Diffusion.forcingExtension_of_mem _ _ hmem
    rw [he]
    exact (p2.covariance t ⟨ht.1.le,ht.2⟩).trans hF
  · intro t ht
    have ht0 := ht.1
    have hden : 0 < γ*(t+τ) := by positivity
    have hbase := hp t ⟨ht.1.le,ht.2⟩ 1
    simp only [iteratedDerivWithin_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at hbase
    have hratio : 1/(γ*(t+τ)) ≤ (1/γ)*(1/h+amp*ell*(4*D)) := by
      calc
        _ ≤ 1/(γ*τ) := one_div_le_one_div_of_le (by positivity) (by nlinarith [ht.1])
        _ = (1/γ)*(1/τ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_min_le_sum hh hq) (by positivity)
    have hamplitude : a*Real.sqrt lev ≤ Real.sqrt lev := mul_le_of_le_one_left (by positivity) ha1
    have hm₁ := mul_le_mul hamplitude hratio (by positivity : (0:ℝ) ≤ 1/(γ*(t+τ))) (by positivity : (0:ℝ) ≤ Real.sqrt lev)
    have hc₁ := mul_le_mul_of_nonneg_right hCγ (by positivity : (0:ℝ) ≤ 1/h)
    have hc₂ := mul_le_mul_of_nonneg_right hCamp (by positivity : (0:ℝ) ≤ ell*D)
    have hm₂ := mul_le_mul_of_nonneg_left (add_le_add hc₁ hc₂) (Real.sqrt_nonneg lev)
    apply hbase.trans
    convert hm₁.trans ?_ using 1
    · ring
    · convert hm₂ using 1 <;> ring
  · intro k t ht
    have ht0 := ht.1
    have htτ : 0 < t+τ := by positivity
    have hratio : 1/(γ*(t+τ)) ≤ Creg/t := by
      calc
        _ ≤ 1/(γ*t) := one_div_le_one_div_of_le (by positivity) (by nlinarith [hτ])
        _ = (1/γ)/t := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hCγ ht.1.le
    have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/(γ*(t+τ))) hratio k
    have hamp₁ : (k.factorial : ℝ)*(a*Real.sqrt lev) ≤ Real.sqrt lev*(k.factorial : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_right ha1 (mul_nonneg (Nat.cast_nonneg k.factorial) (Real.sqrt_nonneg lev))]
    have hb := mul_le_mul hamp₁ hpow (by positivity : (0:ℝ) ≤ (1/(γ*(t+τ)))^k) (by positivity : (0:ℝ) ≤ Real.sqrt lev*(k.factorial : ℝ))
    refine (hp t ⟨ht.1.le,ht.2⟩ k).trans ?_
    simpa only [div_eq_mul_inv,one_mul,inv_pow] using hb

section Restriction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction of all genuine positive-time derivatives to a closed cell
preserves their values, including shared right endpoints. -/
theorem positive_derivatives_restrict (f : ℝ → E) {h A B : ℝ}
    (hAB : A < B) (hA : 0 < A) (hBh : B ≤ h)
    (hder : ∀ k : ℕ, ∀ t ∈ Ioc 0 h,
      DifferentiableWithinAt ℝ (iteratedDerivWithin k f (Icc 0 h)) (Icc 0 h) t)
    (k : ℕ) : EqOn (iteratedDerivWithin k f (Icc A B))
      (iteratedDerivWithin k f (Icc 0 h)) (Icc A B) := by
  have hsub : Icc A B ⊆ Icc 0 h := fun t ht => ⟨hA.le.trans ht.1,ht.2.trans hBh⟩
  have hpos : Icc A B ⊆ Ioc 0 h := fun t ht => ⟨hA.trans_le ht.1,ht.2.trans hBh⟩
  induction k with
  | zero => simp only [iteratedDerivWithin_zero,eqOn_refl]
  | succ k ih =>
    intro t ht
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_succ,
      derivWithin_congr ih (ih ht)]
    exact derivWithin_subset hsub (uniqueDiffOn_Icc hAB t ht) (hder k t (hpos ht))

/-- Actual existence of all positive-time derivatives implies the finite
smoothness used by the sharp Taylor theorem on any closed positive cell. -/
theorem positive_derivatives_contDiffOn (f : ℝ → E) {h A B : ℝ}
    (hAB : A < B) (hA : 0 < A) (hBh : B ≤ h)
    (hder : ∀ k : ℕ, ∀ t ∈ Ioc 0 h,
      DifferentiableWithinAt ℝ (iteratedDerivWithin k f (Icc 0 h)) (Icc 0 h) t)
    (n : ℕ) : ContDiffOn ℝ n f (Icc A B) := by
  have hsub : Icc A B ⊆ Icc 0 h := fun t ht => ⟨hA.le.trans ht.1,ht.2.trans hBh⟩
  apply contDiffOn_of_differentiableOn_deriv
  intro k _ t ht
  have hrest := positive_derivatives_restrict f hAB hA hBh hder k
  exact ((hder k t ⟨hA.trans_le ht.1,ht.2.trans hBh⟩).mono hsub).congr
    (fun y hy => hrest hy) (hrest ht)
end Restriction

/-- The first conclusion of `lem:consist`, now supplied directly from the
literal current regularity predicate and actual dyadic square mesh. -/
theorem regular_quadratic_consistency
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h ell D lev Creg Cm : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hh : 0 < h) (hC : 1 ≤ Creg) (hCm : 4*Creg ≤ Cm)
    (z : EuclideanSpace ℝ ι) (hz : RegularPoint prior (s:=s) hDprior hm hh ell D lev Creg z)
    {m J r i : ℕ} (hmpos : 0 < m) (hrpos : 0 < r)
    (hmesh : Cm*(r : ℝ)^2 ≤ m) (hi : m ≤ i) (hiN : i < (J+1)*m)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let v := exactCenteredVelocity prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z
    let t := elapsedTime h m J i
    let d := elapsedTime h m J (i+1)-t
    ‖SqrtDiffusion.Predictor.vectorInterpolate
      (fun j : Fin (r+1) => t+d*SqrtDiffusion.Predictor.SquareSpaced.node j)
      (fun j => v (t+d*SqrtDiffusion.Predictor.SquareSpaced.node j)) (t+d*θ)-v (t+d*θ)‖ ≤
      24*Real.sqrt lev*(1/2 : ℝ)^r := by
  let v := exactCenteredVelocity prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z
  have hr : 2*r^2 ≤ m := by
    have hmargin : 2*(r : ℝ)^2 ≤ m :=
      (mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ Cm) (sq_nonneg _)).trans hmesh
    exact_mod_cast hmargin
  let T := timeUnit h m J * blockScale (i/m) * (m : ℝ)
  obtain ⟨hT,_,hw⟩ := square_window_geometry hh hmpos hrpos hr hi hiN
  change 0 < T at hT
  have hzero : (0 : ℝ) ∈ Icc (-((r : ℝ)^2)) 1 := ⟨by nlinarith,zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc (-((r : ℝ)^2)) 1 := ⟨by nlinarith,le_rfl⟩
  have hstart := (hw 0 hzero).1
  have hend := (hw 1 hone).2.1
  have hd := sub_pos.mpr (elapsedTime_lt_succ hh hmpos J i)
  have hTh : T/2 < h := by dsimp [T] at *; nlinarith only [hstart,hend,hd]
  have hsmooth := positive_derivatives_contDiffOn v hTh (half_pos hT) le_rfl hz.derivatives (r+1)
  have hder : ∀ y ∈ Icc (T/2) h,
      ‖iteratedDerivWithin (r+1) v (Icc (T/2) h) y‖ ≤
        Real.sqrt lev*((r+1).factorial : ℝ)*(Creg/y)^(r+1) := by
    intro y hy
    rw [positive_derivatives_restrict v hTh (half_pos hT) le_rfl hz.derivatives (r+1) hy]
    exact hz.higher (r+1) y ⟨(half_pos hT).trans_le hy.1,hy.2⟩
  exact quadratic_consistency_current_mesh v hh hmpos hrpos hr hi hiN
    (Real.sqrt_nonneg lev) (by linarith) hCm hmesh hsmooth hder hθ0 hθ1

/-- The startup consistency bound follows from the positive-time source
bound and velocity continuity at zero. No derivative bound at zero is added. -/
theorem regular_startup_consistency
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h ell D lev Creg η t : ℝ} (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hh : 0 < h) (hell : 0 ≤ ell) (hD : 0 ≤ D) (hC : 0 ≤ Creg)
    (hη : 0 < η) (hη1 : η ≤ 1) (hsmall : ell*η*h*D ≤ 1)
    (z : EuclideanSpace ℝ ι) (hz : RegularPoint prior (s:=s) hDprior hm hh ell D lev Creg z)
    (J : ℕ) (ht : t ∈ Icc 0 (h*(1/2 : ℝ)^J)) :
    ‖exactCenteredVelocity prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z t‖ ≤
      2*Creg*Real.sqrt lev*(1/2 : ℝ)^J/η := by
  let v := exactCenteredVelocity prior hDprior hm (le_add_of_nonneg_right (a:=s) hh.le) z
  let C := Creg*Real.sqrt lev*(ell*D+1/h)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hv := exact_velocity_continuous_zero prior (s:=s) hDprior hm hh z
  have hpow : (1/2 : ℝ)^J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hth : t ≤ h := ht.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hpow hh.le])
  have hvt : ‖v t‖ ≤ C*t := by
    by_cases ht0 : t=0
    · simp [ht0,v,hv.2]
    have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hp : ∀ a ∈ Ioc 0 h, ‖v t-v a‖ ≤ C*‖t-a‖ := by
      intro a ha
      apply (convex_Ioc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y hy => ((show DifferentiableWithinAt ℝ v (Icc 0 h) y by
          simpa only [iteratedDerivWithin_zero] using hz.derivatives 0 y hy).hasDerivWithinAt).mono Ioc_subset_Icc_self)
        (fun y hy => hz.first y hy) ha ⟨htp,hth⟩
    have hzero : (0:ℝ) ∈ closure (Ioc 0 h) := by rw [closure_Ioc hh.ne]; exact ⟨le_rfl,hh.le⟩
    have hp0 := le_on_closure hp
      ((continuous_const.sub hv.1).norm.continuousOn)
      ((continuous_const.mul (continuous_const.sub continuous_id).norm).continuousOn) hzero
    simpa only [v,hv.2,sub_zero,Real.norm_of_nonneg ht.1] using hp0
  have hscalar : h*(ell*D+1/h) ≤ 2/η := by
    apply (le_div_iff₀ hη).2
    have heq : h*(ell*D+1/h)*η = ell*η*h*D+η := by field_simp
    rw [heq]
    linarith
  calc
    ‖v t‖ ≤ C*t := hvt
    _ ≤ C*(h*(1/2 : ℝ)^J) := mul_le_mul_of_nonneg_left ht.2 hC0
    _ = (Creg*Real.sqrt lev*(1/2 : ℝ)^J)*(h*(ell*D+1/h)) := by dsimp [C]; ring
    _ ≤ (Creg*Real.sqrt lev*(1/2 : ℝ)^J)*(2/η) :=
      mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ = _ := by ring

end SqrtDiffusion.CurrentUpper
