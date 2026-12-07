import SqrtDiffusion.Diffusion.ReverseSolutionPath
import SqrtDiffusion.Channel.JointPolynomialSmooth
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ContDiff ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The manuscript's exact probability flow on the elapsed clock. -/
def startFlow (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H : ℝ) (hH : 0≤H)
    (z : E) (τ : ℝ) : E :=
  let hab : s≤s+H := le_add_of_nonneg_right hH
  forcingExtension hab (reverseSolutionPath π₀ hD hm (eta := 0) le_rfl hab (z,0)) (s+τ)

theorem continuous_startFlow_start (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H : ℝ) (hH : 0≤H) (τ : ℝ) :
    Continuous (fun z ↦ startFlow π₀ hD hm s H hH z τ) := by
  let hab : s≤s+H := le_add_of_nonneg_right hH
  exact (continuous_eval_const (projIcc s (s+H) hab (s+τ))).comp
    ((continuous_reverseSolutionPath π₀ hD hm (eta := 0) le_rfl hab).comp
      (continuous_id.prodMk continuous_const))

theorem startFlow_deriv (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H : ℝ) (hH : 0≤H)
    (z : E) {τ : ℝ} (ht : τ∈Icc 0 H) :
    HasDerivWithinAt (startFlow π₀ hD hm s H hH z)
      (posteriorMean π₀ (s+τ) (startFlow π₀ hD hm s H hH z τ)) (Icc 0 H) τ := by
  let hab : s≤s+H := le_add_of_nonneg_right hH
  let path := reverseSolutionPath π₀ hD hm (eta := 0) le_rfl hab (z,0)
  let Z := forcingExtension hab path
  let V := fun t ↦ posteriorMean π₀ t (Z t)
  have cont : Continuous V := (contDiff_posteriorMean_joint π₀).continuous.comp (continuous_id.prodMk Z.continuous)
  have rhs : HasDerivAt (fun t ↦ z+∫ r in s..s+t,V r) (V (s+τ)) τ := by
    have FTC := intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable s (s+τ))
      cont.aestronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
    have comp := FTC.scomp τ ((hasDerivAt_id τ).const_add s)
    simpa [Function.comp_def] using comp.const_add z
  have on (t : ℝ) (tt : t∈Icc 0 H) : startFlow π₀ hD hm s H hH z t=z+∫ r in s..s+t,V r := by
    have tmem : s+t∈Icc s (s+H) := ⟨by linarith only [tt.1],by linarith only [tt.2]⟩
    unfold startFlow
    rw [forcingExtension_of_mem hab _ tmem]
    simpa only [reverseDrift,add_zero,one_smul,zero_smul,sub_zero,mul_zero,sqrt_zero,
      zero_sub,add_zero] using reverseSolutionPath_equation π₀ hD hm (eta := 0) le_rfl hab (z,0) ⟨s+t,tmem⟩
  exact rhs.hasDerivWithinAt.congr on (on _ ht)

/-- Material time derivatives of the posterior mean along the probability-flow ODE. -/
def startVelocityJet (π₀ : Measure E) [IsProbabilityMeasure π₀] : ℕ → ℝ×E → E
  | 0 => fun q ↦ posteriorMean π₀ q.1 q.2
  | k+1 => fun q ↦ fderiv ℝ (startVelocityJet π₀ k) q (1,posteriorMean π₀ q.1 q.2)

theorem smooth_startVelocityJet (π₀ : Measure E) [IsProbabilityMeasure π₀] (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (startVelocityJet π₀ k) := by
  induction k with
  | zero => exact contDiff_posteriorMean_joint π₀
  | succ k ih =>
    exact (ih.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (contDiff_const.prodMk (contDiff_posteriorMean_joint π₀))

/-- Formula at every time including the two one-sided endpoints. -/
theorem start_displacement_jet (π₀ : Measure E) [IsProbabilityMeasure π₀] {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s H : ℝ) (hH : 0<H)
    (z : E) (k : ℕ) :
    let Z := startFlow π₀ hD hm s H hH.le z
    let Δ := fun τ ↦ Z τ-z-(exp τ-1) • posteriorMean π₀ s z
    ∀ τ∈Icc 0 H, iteratedDerivWithin (k+1) Δ (Icc 0 H) τ =
      startVelocityJet π₀ k (s+τ,Z τ) - exp τ • posteriorMean π₀ s z := by
  intro Z Δ
  have hd τ (ht : τ∈Icc 0 H) := startFlow_deriv π₀ hD hm s H hH.le z ht
  have unique := uniqueDiffOn_Icc hH
  induction k with
  | zero =>
    intro τ ht
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    exact (((hd τ ht).sub_const z).sub (((hasDerivAt_exp τ).sub_const 1).hasDerivWithinAt.smul_const
      (posteriorMean π₀ s z))).derivWithin (unique τ ht)
  | succ k ih =>
    intro τ ht
    rw [iteratedDerivWithin_succ]
    have chart : HasDerivWithinAt (fun t ↦ (s+t,Z t)) (1,posteriorMean π₀ (s+τ) (Z τ)) (Icc 0 H) τ :=
      ((hasDerivAt_id τ).const_add s).hasDerivWithinAt.prodMk (hd τ ht)
    have jet := ((smooth_startVelocityJet π₀ k).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt τ chart
    have h := jet.sub ((hasDerivAt_exp τ).hasDerivWithinAt.smul_const (posteriorMean π₀ s z))
    exact (h.congr ih (ih τ ht)).derivWithin (unique τ ht)

end SqrtDiffusion.November
