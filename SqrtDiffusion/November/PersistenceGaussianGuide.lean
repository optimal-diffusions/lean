import SqrtDiffusion.November.RegularStartNominal
import SqrtDiffusion.Diffusion.BrownianSpatialGaussian

open MeasureTheory ProbabilityTheory Set Real WithLp
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Vector evaluation under the actual Brownian path law, including zero variance. -/
theorem window_brownian_eval {a b : ℝ} (hab : a≤b) (t : Icc a b) :
    (vectorPathLaw hab ι).map (fun w => w t) =
    (stdGaussian E).map (fun g => sqrt (t.val-a) • g) := by
  let ν := gaussianReal 0 (t.val-a).toNNReal
  have scalar : (scalarPathLaw hab).map (fun w => w t) = ν := by
    rw [(scalar_eval_hasGaussianLaw hab t).map_eq_gaussianReal,scalar_eval_mean,
      ←covariance_self (ContinuousMap.measurable_eval t).aemeasurable,scalar_eval_covariance,min_self]
  have sca : (gaussianReal 0 1).map (sqrt (t.val-a)*·)=ν := by
    rw [gaussianReal_map_const_mul]
    simp [ν,sq_sqrt (sub_nonneg.mpr t.property.1)]
    congr 1
    exact (Real.toNNReal_of_nonneg (sub_nonneg.mpr t.property.1)).symm
  let lift := MeasurableEquiv.toLp 2 (ι → ℝ)
  have split {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f : X → ℝ) (mf : Measurable f) (push : μ.map f=ν) :
      (Measure.pi (fun _ : ι => μ)).map (fun w => lift (fun i => f (w i))) =
      (Measure.pi (fun _ : ι => ν)).map lift := by
    have mtuple : Measurable (fun w : ι → X => fun i => f (w i)) :=
      Measurable.of_eval (fun i => mf.comp (measurable_pi_apply i))
    have : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
    rw [←Function.comp_def,←Measure.map_map lift.measurable mtuple,
      Measure.pi_map_pi (f:= fun _ : ι => f) (fun _ => mf.aemeasurable),push]
  rw [vectorPathLaw,Measure.map_map (ContinuousMap.measurable_eval _) measurable_assemblePath,
    ←map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (show Measurable (toLp 2 : (ι → ℝ) → E) from (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable)]
  exact (split _ _ (ContinuousMap.measurable_eval _) scalar).trans (split (gaussianReal 0 1) (fun y : ℝ => sqrt (t.val-a)*y) (measurable_const.mul measurable_id) sca).symm

def guideClock (η τ : ℝ) : ℝ := exp (2*(η*τ))-1

theorem guideClock_mono {η : ℝ} (he : 0≤η) : Monotone (guideClock η) := by
  intro x y hxy;dsimp [guideClock];gcongr

theorem guideClock_nonneg {η τ : ℝ} (he : 0≤η) (ht : 0≤τ) : 0≤guideClock η τ := by
  apply sub_nonneg.mpr;apply one_le_exp;positivity

/-- The integrating-factor Gaussian representation on a continuous Brownian path. -/
def persistenceGaussianPath (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (s H η : ℝ) (hH : 0≤H) (he : 0≤η) (z : E)
    (w : VectorPath 0 (guideClock η H) ι) : VectorPath s (s+H) ι := by
  let v := fun t : Icc s (s+H) => (1-η)*(t.val-s)
  let clock := fun t : Icc s (s+H) => (⟨guideClock η (t.val-s),guideClock_nonneg he (sub_nonneg.mpr t.property.1),
    guideClock_mono he (by linarith only [t.property.2])⟩ : Icc 0 (guideClock η H))
  let c : ℝ → E := startFlow π₀ hD hm s H hH z
  have hc : Continuous c := (forcingExtension (le_add_of_nonneg_right hH)
    (reverseSolutionPath π₀ hD hm (eta:=0) le_rfl (le_add_of_nonneg_right hH) (z,0))).continuous.comp (continuous_const.add continuous_id)
  have hclock : Continuous clock := by apply Continuous.subtype_mk;dsimp [guideClock];fun_prop
  have hw : Continuous (fun t => w (clock t)) := w.continuous.comp hclock
  exact ⟨fun t => (exp (η*(t.val-s)))⁻¹ • (c (v t)+guideClock η (t.val-s) •
    (exp (v t) • posteriorMean π₀ s z)+w (clock t)),by
      simp_rw [←exp_neg]
      have hv : Continuous v := by dsimp [v];fun_prop
      have hα : Continuous (fun t : Icc s (s+H) => guideClock η (t.val-s)) := by dsimp [guideClock];fun_prop
      have coeff : Continuous (fun t : Icc s (s+H) => exp (-(η*(t.val-s)))) := by fun_prop
      exact coeff.smul (((hc.comp hv).add (hα.smul ((continuous_exp.comp hv).smul continuous_const))).add hw)⟩

theorem measurable_persistenceGaussianPath (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η : ℝ) (hH : 0≤H) (he : 0≤η) (z : E) :
    Measurable (persistenceGaussianPath π₀ hD hm s H η hH he z) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  dsimp [persistenceGaussianPath]
  let u : Icc 0 (guideClock η H) := ⟨guideClock η (t.val-s),guideClock_nonneg he (sub_nonneg.mpr t.property.1),
    guideClock_mono he (by linarith only [t.property.2])⟩
  have me : Measurable (fun w : VectorPath 0 (guideClock η H) ι => w u) := ContinuousMap.measurable_eval u
  exact (measurable_const.add me).const_smul ((exp (η*(t.val-s)))⁻¹)

def persistenceGaussianLaw (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η : ℝ) (hH : 0≤H) (he : 0≤η) (z : E) :=
  (vectorPathLaw (guideClock_nonneg he hH) ι).map (persistenceGaussianPath π₀ hD hm s H η hH he z)

theorem persistenceGaussian_eval (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H η : ℝ) (hH : 0≤H) (he : 0≤η)
    (z : E) {τ : ℝ} (ht : τ∈Icc 0 H) :
    (persistenceGaussianLaw π₀ hD hm s H η hH he z).map
      (fun w => w ⟨s+τ,by linarith only [ht.1],by linarith only [ht.2]⟩) =
    regularStartAffineEndpoint π₀ hD hm s H hH η τ z := by
  let t : Icc 0 (guideClock η H) := ⟨guideClock η τ,guideClock_nonneg he ht.1,guideClock_mono he ht.2⟩
  let F := fun x : E => (exp (η*τ))⁻¹ • (startFlow π₀ hD hm s H hH z ((1-η)*τ)+
    guideClock η τ • (exp ((1-η)*τ) • posteriorMean π₀ s z)+x)
  have mF : Measurable F := by dsimp [F];fun_prop
  have h := congrArg (fun μ : Measure E => μ.map F) (window_brownian_eval (ι:=ι) (guideClock_nonneg he hH) t)
  rw [Measure.map_map mF (ContinuousMap.measurable_eval _),Measure.map_map mF (by fun_prop)] at h
  have clock : guideClock η τ=(exp (η*τ))^2-1 := by simp [guideClock,two_mul,exp_add,pow_two]
  rw [persistenceGaussianLaw,Measure.map_map (ContinuousMap.measurable_eval _) (measurable_persistenceGaussianPath π₀ hD hm s H η hH he z)]
  simpa [Function.comp_def,persistenceGaussianPath,regularStartAffineEndpoint,t,F,clock] using h

end SqrtDiffusion.November
