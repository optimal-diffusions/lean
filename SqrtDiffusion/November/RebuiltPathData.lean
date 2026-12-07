import SqrtDiffusion.November.RebuiltPhysicalPrefix
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The clock, Gaussian envelope and pointwise weighted-generator suppliers
on the original unconditioned reverse history. -/
theorem rebuilt_path_data (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b s : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hu : η≤1) (hab : a≤b) (hs : 0<s) (prec : s^2=1-(1/64:ℝ)) :
    let f := rebuiltPhysicalFields π₀ hD hm hη hab s
    Measurable (Function.uncurry f.speed) ∧ (∀ p,Continuous (fun r ↦ f.speed r p)) ∧
    Measurable (Function.uncurry f.envelope) ∧ ∀ r p,
    0≤f.speed r p ∧ f.speed r p≤f.trace r p ∧ 0≤f.tilted r p ∧
    f.trace r p+|f.potential r p|+f.tilted r p≤f.envelope r p ∧
    f.potential r p≤f.trace r p/2 ∧
    f.generator r p≤ -(1-η)^2*f.fisher r p-η*(f.speed r p)^2+63*f.tilted r p := by
  intro f
  let Ω := E × VectorPath a b ι
  let z := fun r (p : Ω) ↦ forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab p) (a+r)
  have time : Continuous (fun y : ℝ × Ω ↦ a+y.1) := continuous_const.add continuous_fst
  let T := projIcc a b hab
  have ct : Continuous T := continuous_projIcc
  let ev : VectorPath a b ι × Icc a b → E := fun y ↦ y.1 y.2
  have ce : Continuous ev := continuous_eval
  have cp : Continuous (fun y : ℝ × Ω ↦ (reverseSolutionPath π₀ hD hm hη hab y.2,T (a+y.1))) :=
    ((continuous_reverseSolutionPath π₀ hD hm hη hab).comp continuous_snd).prodMk (ct.comp time)
  have data := time.prodMk (ce.comp cp)
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  have speed := (occupation_continuous_F π₀ h₂).comp data
  have mM := (measurable_posteriorThetaExponentialMoment π₀).comp data.measurable
  refine ⟨speed.measurable,fun p ↦ ?_,mM.log.const_mul 256,?_⟩
  · have fixed : Continuous (fun r : ℝ ↦ (r,p)) := continuous_id.prodMk continuous_const
    have result := speed.comp fixed
    exact result
  intro r p
  let u := a+r
  let x := z r p
  have mean := occupation_observable_mean π₀ u x
  have dom := integral_mono_of_nonneg (ae_of_all _ fun v ↦ (occupation_observable_bounds π₀ u x v).1)
    ((memLp_posteriorFluctuation π₀ u x 2).integrable_norm_pow')
    (ae_of_all _ fun v ↦ (occupation_observable_bounds π₀ u x v).2)
  have sh : f.speed r p≤f.trace r p := mean.ge.trans (dom.trans_eq (integral_posteriorFluctuation_norm_sq π₀ u x))
  have drift := physical_scaled_occupation_drift π₀ h₂ η (1/64) s u hη hu hs (by norm_num) (by norm_num) prec x
  have es : (f.speed r p)^2=covarianceEnergy π₀ u x := sq_sqrt (covarianceEnergy_nonneg π₀ u x)
  refine ⟨sqrt_nonneg _,sh,integral_nonneg (fun v ↦ add_nonneg (sq_nonneg _) (abs_nonneg _)),
    (rebuilt_intrinsic_mark π₀ hs prec u x).2,occupation_potential_le_half_trace π₀ _ s u hs (by norm_num) prec x,?_⟩
  rw [es]
  norm_num at drift
  rw [neg_mul]
  exact drift

/-- Channel covering gives the weighted budget at every deterministic time
of a path having that channel marginal. Histories can be weighted dependently. -/
theorem rebuilt_path_budget (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b s δ d q rate : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hu : η≤1) (hab : a≤b) (hs : 0<s) (prec : s^2=1-(1/64:ℝ))
    (hδ : 0<δ) (endTime : b≤-log δ/2) (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hq : 0≤q) (hr : 0≤rate) (r : ℝ) (mem : r∈Icc 0 (b-a)) :
    let f := rebuiltPhysicalFields π₀ hD hm hη hab s
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := fun p ↦ forcingExtension hab (reverseSolutionPath π₀ hD hm hη hab p) (a+r)
    let W := f.weight rate q r
    let B := f.envelope r
    let X := fun p ↦ W p*(B p+(B p)^2/(4096*(d+q)))
    P.map Z=outputLaw π₀ (a+r) → Integrable X P ∧ (∫ p,X p ∂P)≤7*(4096*(d+q))*(∫ p,W p ∂P) := by
  intro f P Z W B X law
  have dat := rebuilt_path_data π₀ hD hm hη hu hab hs prec
  have tim : a+r ∈ Icc a b := by constructor <;> linarith only [mem.1,mem.2]
  have mz : Measurable Z := by
    have eq : Z=fun p ↦ reverseSolutionPath π₀ hD hm hη hab p ⟨a+r,tim⟩ :=
      funext fun p ↦ forcingExtension_of_mem hab _ tim
    rw [eq]
    exact measurable_reverseSolutionPath_eval π₀ hD hm hη hab _
  have mw : Measurable W := ((measurable_const.mul (measurable_covariance_occupation f.speed dat.1 r)).min measurable_const).exp
  have Bpos p : 0≤B p := mul_nonneg (by norm_num : (0:ℝ)≤256) (log_nonneg (rebuilt_intrinsic_mark π₀ hs prec (a+r) (Z p)).1)
  have fixed : Measurable (fun p : E × VectorPath a b ι ↦ (r,p)) := measurable_const.prodMk measurable_id
  have mb := dat.2.2.1.comp fixed
  apply rebuilt_history_envelope P π₀ hs prec hδ (tim.2.trans endTime) hd hq Z mz law W B mw
    mb _ _ Bpos (fun _ ↦ le_rfl)
  · intro p
    exact one_le_exp_iff.mpr (le_min (mul_nonneg hr (intervalIntegral.integral_nonneg mem.1
      (fun u _ ↦ (dat.2.2.2 u p).1))) (by positivity))
  · exact fun _ ↦ exp_le_exp.mpr (min_le_right _ _)

end SqrtDiffusion.November
