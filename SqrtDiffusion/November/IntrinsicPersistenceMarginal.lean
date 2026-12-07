import SqrtDiffusion.November.PersistenceObservable
import SqrtDiffusion.November.PersistenceSegmentLaw
import SqrtDiffusion.November.FrozenOccupationGamma
import SqrtDiffusion.November.PhysicalStepOccupation
import SqrtDiffusion.Channel.PosteriorThetaConditional
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The conditional exponential moment from the covering-number theorem
controls the Frobenius covariance speed itself at every observation. -/
theorem covariance_speed_exp_le_posterior (π₀ : Measure E) [IsProbabilityMeasure π₀] (u : ℝ) (z : E) :
    exp (sqrt (covarianceEnergy π₀ u z)/32) ≤ posteriorThetaExponentialMoment π₀ u z := by
  let ν := posterior π₀ u z
  let X := fun x ↦ ‖posteriorFluctuation π₀ u z x‖^2
  let f := fun x ↦ X x/32
  have ix : Integrable X ν := (memLp_posteriorFluctuation π₀ u z 2).integrable_norm_pow'
  have fi : Integrable f ν := ix.div_const 32
  have speed : sqrt (covarianceEnergy π₀ u z) ≤ ∫ x,X x ∂ν := by
    rw [←occupation_observable_mean π₀ u z]
    exact integral_mono_of_nonneg (ae_of_all _ fun x ↦ (occupation_observable_bounds π₀ u z x).1) ix
      (ae_of_all _ fun x ↦ (occupation_observable_bounds π₀ u z x).2)
  have bd x : exp (f x) ≤ exp ((1/32:ℝ)*posteriorTheta π₀ u z x) := by
    apply exp_le_exp.mpr
    change ‖posteriorFluctuation π₀ u z x‖^2/32 ≤ (1/32:ℝ)*(_+_)
    linarith only [abs_nonneg ⟪z-posteriorMean π₀ u z,posteriorFluctuation π₀ u z x⟫_ℝ]
  have iBig := integrable_posterior_theta_exp π₀ u z
  have ei : Integrable (exp ∘ f) ν := iBig.mono' (continuous_exp.comp_aestronglyMeasurable fi.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (exp_pos _).le).le.trans (bd x))
  have j := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all ν fun x ↦ mem_univ (f x)) fi ei
  calc
    _ ≤ exp (∫ x,f x ∂ν) := by rw [show (∫ x,f x ∂ν)=(∫ x,X x ∂ν)/32 from integral_div 32 X];exact exp_le_exp.mpr (by linarith only [speed])
    _ ≤ ∫ x,exp (f x) ∂ν := j
    _ ≤ _ := integral_mono ei iBig bd

/-- Under the exact channel law, the upper tail needs only the original
support-cover dimension hypothesis. The bound follows from the audited
conditional exponential moment. -/
theorem intrinsic_output_covariance_tail (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {u δ d p : ℝ} (hδ : 0<δ) (time : u ≤ -log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support ≤ d) :
    (outputLaw π₀ u).real {z | 32*(16*d+p) ≤ sqrt (covarianceEnergy π₀ u z)} ≤ exp (-p) := by
  apply (measureReal_mono (μ := outputLaw π₀ u) _).trans (posteriorThetaExponentialMoment_markov π₀ hδ time p)
  intro z hz
  apply (exp_le_exp.mpr _).trans (covariance_speed_exp_le_posterior π₀ u z)
  change 32*(16*d+p) ≤ sqrt (covarianceEnergy π₀ u z) at hz
  linarith only [hz,hd]

/-- Transfer the one-time bound to the original path using its prefix law.
The channel marginal equality is the October reverseSolutionPath_endpoint_law. -/
theorem physical_fixed_covariance_tail (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b δ d p : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D)
    (hη : 0 ≤ η) (hab : a ≤ b) (t : Icc a b) (hδ : 0 < δ) (time : t.val ≤ -log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support ≤ d)
    (marginal : visitStateLaw π₀ hD hm hη t.2.1 = outputLaw π₀ t) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    P.real {ω | 32*(16*d+p) ≤ visitCovariance π₀ hD hm hη hab t ω} ≤ exp (-p) := by
  intro P
  let hi := {z | 32*(16*d+p) ≤ sqrt (covarianceEnergy π₀ t z)}
  have mh : MeasurableSet hi := measurableSet_le measurable_const (measurable_covarianceEnergy π₀ t.val).sqrt
  have equ : P.real {ω | 32*(16*d+p) ≤ visitCovariance π₀ hD hm hη hab t ω} = (outputLaw π₀ t).real hi := by
    rw [←marginal, ←physical_visit_state_law π₀ hD hm hη t.2.1 t.2.2, map_measureReal_apply
      (measurable_reverseSolutionPath_eval π₀ hD hm hη hab t) mh]
    simp only [visitCovariance,forcingExtension_of_mem hab _ t.2]
    rfl
  rw [equ]
  exact intrinsic_output_covariance_tail π₀ hδ time hd

/-- All allowed levels satisfy the one-time threshold in this range.
Specializing the rounded coarse-step inequality gives persistence without
local Gaussian or clipping hypotheses for half ≤ η ≤ one. -/
theorem physical_half_eta_persistence (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b δ d ℓ conf hf hc σ : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D)
    (hη : 1/2 ≤ η) (hab : a ≤ b) (hδ : 0 < δ) (endTime : b ≤ -log δ/2)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support ≤ d) (hℓ : 0 ≤ ℓ) (hc₁ : 0 ≤ conf)
    (hcpos : 0 < hc) (_hσ : 0 < σ) (coarse : hc ≤ 4*σ/max (η*(d+ℓ)) (sqrt (d+ℓ))) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let hη₀ : 0 ≤ η := by linarith
    (∀ t : Icc a b, visitStateLaw π₀ hD hm hη₀ t.2.1 = outputLaw π₀ t) →
    TwoTimePersistence P (visitCovariance π₀ hD hm hη₀ hab) a b hf hc σ (64*(16+conf)) (exp (-(conf*ℓ))) := by
  intro P hη₀ marginals r t L hLow _ har hrt htv hvb
  let p := conf*ℓ
  have d1 := (one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd
  have pos : 0 < max (η*(d+ℓ)) (sqrt (d+ℓ)) := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have base : η*(d+ℓ) ≤ 4*σ/hc := (le_max_left _ _).trans
    ((le_div_iff₀ hcpos).mpr (by simpa only [mul_comm] using (le_div_iff₀ pos).mp coarse))
  have lower : (d+ℓ)/2 ≤ L := by nlinarith only [base,hLow,mul_nonneg (show 0 ≤ η-1/2 by linarith) (show 0 ≤ d+ℓ by linarith)]
  have thresh : 32*(16*d+p) ≤ 64*(16+conf)*L := by
    dsimp only [p]
    nlinarith only [mul_le_mul_of_nonneg_left lower (show 0≤64*(16+conf) by positivity),mul_nonneg hc₁ (zero_le_one.trans d1),hℓ]
  have tim : t ∈ Icc a b := ⟨har.trans hrt.le,htv.trans hvb⟩
  have bound := physical_fixed_covariance_tail π₀ (p := p) hD hm hη₀ hab ⟨t,tim⟩ hδ (tim.2.trans endTime) hd (marginals ⟨t,tim⟩)
  exact (measureReal_mono (μ := P) (fun ω h ↦ thresh.trans (show 64*(16+conf)*L < visitCovariance π₀ hD hm hη₀ hab t ω from h.2).le)).trans bound

end SqrtDiffusion.November
