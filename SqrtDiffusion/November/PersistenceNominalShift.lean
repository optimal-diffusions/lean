import SqrtDiffusion.November.PersistenceCalibratedNumerator

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Real displacement from the Euler center, integrated from the k=0 part of P2. -/
theorem persistence_flow_displacement (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H τ₀ L cA Cd Cr Cf : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D) (hh : 0<H)
    (rP : ℕ) (z : E) (p2 : z∈startP2 π₀ hD hm s H hh rP τ₀ L cA Cd Cr Cf)
    {v : ℝ} (hv : v∈Icc 0 H) :
    ‖startFlow π₀ hD hm s H hh.le z v-z-(exp v-1) • posteriorMean π₀ s z‖≤Cd*(cA*sqrt L)*v := by
  let Z := startFlow π₀ hD hm s H hh.le z
  let m := posteriorMean π₀ s z
  let f := fun t => Z t-z-(exp t-1) • m
  let f' := fun t => posteriorMean π₀ (s+t) (Z t)-exp t • m
  have deriv t (ht : t∈Icc 0 H) : HasDerivWithinAt f (f' t) (Icc 0 H) t :=
    ((startFlow_deriv π₀ hD hm s H hh.le z ht).sub_const z).sub
      (((hasDerivAt_exp t).sub_const 1).hasDerivWithinAt.smul_const m)
  have bound t (ht : t∈Icc 0 H) : ‖f' t‖≤Cd*(cA*sqrt L) := by
    simpa only [startVelocityJet,Nat.factorial_zero,Nat.cast_one,mul_one,pow_zero] using (p2 t ht).1 0 (by omega)
  have Z0 : Z 0=z := by
    dsimp only [Z,startFlow];rw [add_zero,forcingExtension_of_mem _ _ (show s∈Icc s (s+H) from ⟨le_rfl,by linarith⟩)]
    exact reverseSolutionPath_initial π₀ hD hm le_rfl _ (z,0)
  have zero : f 0=0 := by simp [f,Z0]
  have est := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le deriv bound (convex_Icc _ _)
    (show (0:ℝ)∈Icc 0 H from ⟨le_rfl,hh.le⟩) hv
  simpa only [zero,sub_zero,Real.norm_of_nonneg hv.1] using est

/-- Likelihood at a real displacement from the exact Euler center. This
retains both the start residual and the signed quadratic attenuation. -/
theorem persistence_euler_posterior (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s : ℝ) {v : ℝ} (hv : 0<v) (z δ : E) :
    let b := exp v
    let a := b^2-1
    let m := posteriorMean π₀ s z
    let y := z+(b-1) • m+δ
    let U := posteriorFluctuation π₀ s z
    let W := fun t => (b-1)*⟪z-m,U t⟫_ℝ+b*⟪δ,U t⟫_ℝ-a*‖U t‖^2/2
    let ν := posterior π₀ s z
    posterior π₀ (s+v) y=ν.tilted W ∧
      exp (-(a*(∫ t,‖U t‖^2 ∂ν))/2)≤∫ t,exp (W t) ∂ν := by
  intro b a m y U W ν
  have bp : 1<b := one_lt_exp_iff.mpr hv
  have ha : 0<a := by dsimp only [a];nlinarith only [bp,sq_nonneg (b-1)]
  let l := (b-1) • (z-m)+b • δ
  let c := m+a⁻¹ • l
  have obs : b • y=z+a • c+sqrt a • (0:E) := by
    dsimp only [c]
    rw [smul_zero,add_zero,smul_add a m _,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    dsimp only [y,l,a];module
  have id : (fun t => windowTilt a (c-m) 0 (U t))=W := by
    funext t
    simp only [windowTilt,inner_zero_right,mul_zero,zero_sub,c,add_sub_cancel_left,
      l,inner_smul_left,conj_trivial,inner_add_left,W]
    field_simp [ha.ne']
    ring
  have eq := window_affine_posterior_tilt π₀ s a b z y c 0 (exp_pos v) (show b^2=1+a by dsimp [a];ring) obs
  rw [show log b=v from log_exp v,id] at eq
  have mu : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have low := (window_tilt_normalizer ν U mu (memLp_posteriorFluctuation π₀ s z 2)
    (integral_posteriorFluctuation π₀ s z) a (c-m) 0 ha.le).2
  refine ⟨eq,?_⟩
  have e t : windowTilt a (c-m) 0 (U t)=W t := congrFun id t
  dsimp only at low
  simp_rw [e] at low
  simpa only [neg_mul] using low

end SqrtDiffusion.November
