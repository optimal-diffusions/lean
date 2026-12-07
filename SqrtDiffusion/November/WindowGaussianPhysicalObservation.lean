import SqrtDiffusion.November.WindowAffinePosteriorTilt
import SqrtDiffusion.November.WindowGaussianGramEnvelope

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Exact law of two independent tilted posterior draws, retaining the
normalizer and the fourth power from scaling the signal by b. -/
theorem window_tilted_pair_integral {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (W : Ω → ℝ) (mW : Measurable W)
    (f : Ω×Ω → ℝ) (b : ℝ) :
    let Z := ∫ x, exp (W x) ∂ν
    (∫ z, b^4*f z ∂(ν.tilted W).prod (ν.tilted W)) =
      (b^4/Z^2)*(∫ z,f z*(exp (W z.1)*exp (W z.2)) ∂ν.prod ν) := by
  intro Z
  let w := fun x ↦ ENNReal.ofReal (exp (W x)/Z)
  have mw : Measurable w := (mW.exp.div_const _).ennreal_ofReal
  have hZ : 0≤Z := integral_nonneg fun _ ↦ (exp_pos _).le
  change (∫ z,b^4*f z ∂(ν.withDensity w).prod (ν.withDensity w))=_
  rw [prod_withDensity mw mw,integral_withDensity_eq_integral_toReal_smul (f := fun z : Ω×Ω ↦ w z.1*w z.2)
    ((mw.comp measurable_fst).mul (mw.comp measurable_snd))
    (ae_of_all _ (fun z ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)),
    ←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [w,ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hZ),smul_eq_mul]
  ring

/-- Conversion from the physical updated posterior to the shared-Gaussian
raw Gram integral on the centered nominal posterior. -/
theorem window_affine_covariance_domination (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (u a b : ℝ) (x y anchor g : E) (hb : 0<b)
    (prec : b^2=1+a) (obs : b • y=x+a • anchor+sqrt a • g) :
    let m := posteriorMean π₀ u x
    let U := posteriorFluctuation π₀ u x
    let ν := posterior π₀ u x
    let W := windowTilt a (anchor-m) g
    let Z := ∫ v,exp (W (U v)) ∂ν
    let η₀ := ν.map U
    covarianceEnergy π₀ (u+log b) y ≤ (b^4/Z^2)*
      (∫ z : E×E,⟪z.1,z.2⟫_ℝ^2*(exp (W z.1)*exp (W z.2)) ∂η₀.prod η₀) := by
  intro m U ν W Z η₀
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have mw : Measurable W := by unfold W windowTilt;fun_prop
  have old := window_posterior_covariance_le_raw π₀ hπ (u+log b) y (b • m)
  have htilt := window_affine_posterior_tilt π₀ u a b x y anchor g hb prec obs
  change covarianceEnergy _ _ _ ≤ ∫ z : E×E, _ ∂(posterior π₀ (u+log b) y).prod (posterior π₀ (u+log b) y) at old
  rw [htilt] at old
  apply old.trans_eq
  have scale v : exp (u+log b) • v-b • m=b • U v := by
    dsimp [U,posteriorFluctuation,m];rw [smul_sub,exp_add,exp_log hb,smul_smul,mul_comm]
  simp only [scale,real_inner_smul_left,real_inner_smul_right]
  rw [show (fun z : E×E ↦ (b*(b*⟪U z.1,U z.2⟫_ℝ))^2) = fun z ↦ b^4*⟪U z.1,U z.2⟫_ℝ^2 by funext;ring]
  rw [window_tilted_pair_integral ν (fun v ↦ W (U v)) (mw.comp mU) (fun z ↦ ⟪U z.1,U z.2⟫_ℝ^2)]
  congr 1
  rw [show η₀.prod η₀=(ν.prod ν).map (Prod.map U U) from Measure.map_prod_map ν ν mU mU,
    integral_map (mU.prodMap mU).aemeasurable (by fun_prop : Measurable (fun z : E×E ↦ ⟪z.1,z.2⟫_ℝ^2*(exp (W z.1)*exp (W z.2)))).aestronglyMeasurable]
  rfl

/-- Fixed-time, dimension-free Gaussian-reference covariance tail at the
actual affine observation. Only nominal posterior controls enter the theorem. -/
theorem window_affine_covariance_tail (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) (u a b k c T K V H : ℝ) (x anchor : E)
    (ha : 0≤a) (hb : 0<b) (prec : b^2=1+a) (hk : 1≤k) (hc : 0<c) (hv : 0≤V) (hH : 0≤H)
    (small : k*a≤c/4) (cut : k*a*T≤1) (tail : 2*K≤c*T/4) :
    let U := posteriorFluctuation π₀ u x
    let ν := posterior π₀ u x
    let m := posteriorMean π₀ u x
    let D := exp (a*‖anchor-m‖^2)*(exp 1*V+16/c^2)
    let Q := fun g : E ↦ b⁻¹ • (x+a • anchor+sqrt a • g)
    Integrable (fun v ↦ exp (c*‖U v‖^2)) ν →
    (∫ v,exp (c*‖U v‖^2) ∂ν)≤exp K → covarianceEnergy π₀ u x≤V →
    b^4*exp (a*(∫ v,‖U v‖^2 ∂ν))*(2*exp 1*D)≤H^2 →
    (stdGaussian E).real {g | H<sqrt (covarianceEnergy π₀ (u+log b) (Q g))} ≤ exp (-k) := by
  intro U ν m D Q ie em vBd threshold
  let η₀ := ν.map U
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  let : IsProbabilityMeasure η₀ := (Measure.isProbabilityMeasure_map_iff (μ := ν) mU.aemeasurable).mpr inferInstance
  have mg : Measurable (fun z : E×E ↦ ⟪z.1,z.2⟫_ℝ^2) := by fun_prop
  have pair : η₀.prod η₀=(ν.prod ν).map (Prod.map U U) := Measure.map_prod_map ν ν mU mU
  have expM : Measurable (fun z : E ↦ exp (c*‖z‖^2)) := by fun_prop
  have e1 : Integrable (fun z ↦ exp (c*‖z‖^2)) η₀ :=
    (integrable_map_measure expM.aestronglyMeasurable mU.aemeasurable).mpr ie
  have e2 : (∫ z,exp (c*‖z‖^2) ∂η₀) ≤ exp K := by rw [integral_map mU.aemeasurable expM.aestronglyMeasurable];exact em
  have lp : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u x 2
  have ii := window_inner_pair_integrable (ν := ν) (X := U) (Y := U) mU mU lp lp
  have ig : Integrable (fun z : E×E ↦ ⟪z.1,z.2⟫_ℝ^2) (η₀.prod η₀) := by
    rw [pair]
    apply (integrable_map_measure (μ := ν.prod ν) (f := Prod.map U U) mg.aestronglyMeasurable (mU.prodMap mU).aemeasurable).mpr
    exact ii
  have gi : (∫ z : E×E,⟪z.1,z.2⟫_ℝ^2 ∂η₀.prod η₀)≤V := by
    rw [pair,integral_map (mU.prodMap mU).aemeasurable mg.aestronglyMeasurable]
    exact (window_posterior_pair_gram π₀ hπ u x).le.trans vBd
  have raw := window_raw_gram_tail η₀ (anchor-m) ha hk hc hv small cut tail e1 e2 ig gi
  apply (measureReal_mono (μ := stdGaussian E) (s₁ := {g | H<sqrt (covarianceEnergy π₀ (u+log b) (Q g))}) _).trans raw
  intro g high
  change H<sqrt (covarianceEnergy π₀ (u+log b) (Q g)) at high
  let W := windowTilt a (anchor-m) g
  let Z := ∫ v,exp (W (U v)) ∂ν
  let X := ∫ z : E×E,⟪z.1,z.2⟫_ℝ^2*(exp (W z.1)*exp (W z.2)) ∂η₀.prod η₀
  let S := ∫ v,‖U v‖^2 ∂ν
  change 2*exp 1*D < X
  have dom : covarianceEnergy π₀ (u+log b) (Q g)≤b^4/Z^2*X :=
    window_affine_covariance_domination π₀ hπ u a b x (Q g) anchor g hb prec (by simp [Q,smul_smul,hb.ne'])
  have normbd : exp (-a*S/2)≤Z := (window_tilt_normalizer ν U mU lp (integral_posteriorFluctuation π₀ u x) a (anchor-m) g ha).2
  have zp := (exp_pos _).trans_le normbd
  have normFactor : exp (-a*S/2)^2 = (exp (a*S))⁻¹ := by rw [←exp_nat_mul,←exp_neg];congr 1;push_cast;ring
  have inv : 1/Z^2≤exp (a*S) := by
    have bnd := (sq_le_sq₀ (exp_pos _).le zp.le).mpr normbd
    rw [normFactor,←one_div] at bnd
    exact (div_le_iff₀ (sq_pos_of_pos zp)).mpr (by simpa [mul_comm] using (div_le_iff₀ (exp_pos _)).mp bnd)
  have x0 : 0≤X := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have now := dom.trans (mul_le_mul_of_nonneg_right (show b^4/Z^2≤b^4*exp (a*S) by
    rw [div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left inv (by positivity)) x0)
  by_contra! hyp
  have too := (mul_le_mul_of_nonneg_left hyp (show 0≤b^4*exp (a*S) by positivity)).trans threshold
  exact (not_lt_of_ge (now.trans too)) ((lt_sqrt hH).mp high)

end SqrtDiffusion.November
