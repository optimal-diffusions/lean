import SqrtDiffusion.Predictor.NovemberCausalExactFlowRegularity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! The probability-flow map expands Euclidean distances. Its Borel
left inverse therefore exists, with no compact-support assumption. -/
noncomputable section
open MeasureTheory Set InnerProductSpace
open SqrtDiffusion.Diffusion
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem posteriorMean_monotone_inner (prior : Measure E) [IsProbabilityMeasure prior]
    (hm : MemLp id 2 prior) (s : ℝ) (x y : E) :
    0 ≤ inner ℝ (x-y) (Channel.posteriorMean prior s x-Channel.posteriorMean prior s y) := by
  let w := x-y
  let z : ℝ → E := fun θ => y+θ • w
  let g : ℝ → ℝ := fun θ => inner ℝ w (Channel.posteriorMean prior s (z θ))
  have hg (θ : ℝ) : HasDerivAt g (inner ℝ w (Channel.posteriorCovariance prior s (z θ) w)) θ := by
    have hz : HasDerivAt z w θ := by
      simpa [z] using (((hasDerivAt_id θ).smul_const w).const_add y)
    have hp := (Channel.hasFDerivAt_posteriorMean prior hm s (z θ)).comp_hasDerivAt θ hz
    exact (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt θ hp
  have hmono : Monotone g :=
    monotone_of_hasDerivAt_nonneg hg (fun θ => by
      rw [real_inner_comm]; exact Channel.posteriorCovariance_nonneg prior s (z θ) w)
  have h0 : z 0 = y := by simp [z]
  have h1 : z 1 = x := by dsimp [z,w]; rw [one_smul]; abel
  have hle := hmono (show (0:ℝ)≤1 by norm_num)
  change inner ℝ w (Channel.posteriorMean prior s (z 0)) ≤
    inner ℝ w (Channel.posteriorMean prior s (z 1)) at hle
  rw [h0,h1] at hle
  rw [inner_sub_right]
  exact sub_nonneg.mpr hle

theorem exactElapsed_hasDerivWithinAt
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 ≤ H) (z : E) {t : ℝ} (ht : t ∈ Icc 0 H) :
    let hab : s ≤ s+H := le_add_of_nonneg_right hH
    HasDerivWithinAt (exactElapsed prior hD hm hab z)
      (exactElapsedVelocity prior hD hm hab z t) (Icc 0 H) t := by
  intro hab
  let f := exactElapsed prior hD hm hab z
  let v := exactElapsedVelocity prior hD hm hab z
  have hC : Continuous f :=
    (forcingExtension hab (exactFlow prior hD hm hab z)).continuous.comp
      (continuous_const.add continuous_id)
  have hv : Continuous v :=
    (continuous_posteriorMean_joint prior (memLp_prior_of_nn_moment prior hm)).comp
      ((continuous_const.add continuous_id).prodMk hC)
  have hd := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  refine (hd.const_add z).hasDerivWithinAt.congr ?_ ?_
  · intro u hu
    have he := (exactElapsed_integral prior hD hm hab z ⟨hu.1,by linarith [hu.2]⟩).2
    change f u = z + ∫ r in 0..u,v r
    rw [he]
    abel
  · have he := (exactElapsed_integral prior hD hm hab z ⟨ht.1,by linarith [ht.2]⟩).2
    change f t = z + ∫ r in 0..t,v r
    rw [he]
    abel

theorem exactElapsed_sqDist_nondecreasing
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 ≤ H) (x y : E) :
    let hab : s ≤ s+H := le_add_of_nonneg_right hH
    MonotoneOn (fun t => ‖exactElapsed prior hD hm hab x t-exactElapsed prior hD hm hab y t‖^2)
      (Icc 0 H) := by
  intro hab
  let f := exactElapsed prior hD hm hab x
  let g := exactElapsed prior hD hm hab y
  have hcont (z : E) : Continuous (exactElapsed prior hD hm hab z) :=
    (forcingExtension hab (exactFlow prior hD hm hab z)).continuous.comp
      (continuous_const.add continuous_id)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (((hcont x).sub (hcont y)).norm.pow 2).continuousOn
    (f' := fun t => 2 * inner ℝ (f t-g t)
      (Channel.posteriorMean prior (s+t) (f t)-Channel.posteriorMean prior (s+t) (g t)))
  · intro t ht
    have ht' := interior_subset ht
    have hx := exactElapsed_hasDerivWithinAt prior (s := s) hD hm hH x ht'
    have hy := exactElapsed_hasDerivWithinAt prior (s := s) hD hm hH y ht'
    exact ((hx.sub hy).norm_sq).mono interior_subset
  · intro t _
    exact mul_nonneg (by norm_num) (posteriorMean_monotone_inner prior
      (memLp_prior_of_nn_moment prior hm) _ _ _)

theorem exactElapsed_eval_injective
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 ≤ H) {t : ℝ} (ht : t ∈ Icc 0 H) :
    let hab : s ≤ s+H := le_add_of_nonneg_right hH
    Function.Injective (fun x => exactElapsed prior hD hm hab x t) := by
  intro hab x y he
  have h := exactElapsed_sqDist_nondecreasing prior (s := s) hD hm hH x y
    ⟨le_rfl,hH⟩ ht ht.1
  simp only [exactElapsed_initial,he,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))

/-- A measurable inverse of the genuine probability flow at the end of
the zero-noise substep. Equations are pointwise on all earlier starts. -/
theorem exactElapsed_end_measurable_inverse
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 ≤ H) :
    let hab : s ≤ s+H := le_add_of_nonneg_right hH
    let f : E → E := fun x => exactElapsed prior hD hm hab x H
    Measurable f ∧ (Channel.outputLaw prior s).map f = Channel.outputLaw prior (s+H) ∧
      ∃ g : E → E, Measurable g ∧ Function.LeftInverse g f := by
  intro hab f
  let t : Icc s (s+H) := ⟨s+H,hab,le_rfl⟩
  have hf' : f = fun x => exactFlow prior hD hm hab x t := by
    funext x
    exact forcingExtension_of_mem hab (exactFlow prior hD hm hab x) t.2
  have hf : Measurable f := hf'.symm ▸ measurable_exactFlow_eval prior hD hm hab t
  have hprob : (Channel.outputLaw prior s).map f = Channel.outputLaw prior (s+H) :=
    hf'.symm ▸ exactFlow_eval_law prior hD hm hab t
  have hinj : Function.Injective f :=
    exactElapsed_eval_injective prior (s := s) hD hm hH ⟨hH,le_rfl⟩
  have he := hf.measurableEmbedding hinj
  exact ⟨hf,hprob,he.invFun,he.measurable_invFun,he.leftInverse_invFun⟩

end SqrtDiffusion.Predictor.NovemberCausal
