import SqrtDiffusion.Algorithm.V3KLAuxReverseKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Feller test integrals for both actual reverse and localization kernels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.CurrentMatching.Observation
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Oracle
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem continuous_reverseTransition_test {D eta s u : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (heta : 0≤eta) (hsu : s≤u) (g : BoundedContinuousFunction E ℝ) :
    Continuous (fun x => ∫ y,g y ∂reverseTransitionKernel prior hD hm heta hsu x) := by
  have he : (fun x => ∫ y,g y ∂reverseTransitionKernel prior hD hm heta hsu x)=
      fun x => ∫ w : VectorPath s u ι,g (reverseSolutionPath prior hD hm heta hsu (x,w) ⟨u,hsu,le_rfl⟩)
        ∂vectorPathLaw hsu ι := by
    funext x
    rw [reverseTransitionKernel_apply]
    have hEval : Measurable (fun w : VectorPath s u ι =>
        reverseSolutionPath prior hD hm heta hsu (x,w) ⟨u,hsu,le_rfl⟩):=
      (ContinuousMap.measurable_eval (⟨u,hsu,le_rfl⟩ : Icc s u)).comp
        ((measurable_reverseSolutionPath prior hD hm heta hsu).comp
          (show Measurable (fun w : VectorPath s u ι => (x,w)) from measurable_const.prodMk measurable_id))
    exact integral_map hEval.aemeasurable g.continuous.aestronglyMeasurable

  rw [he]
  have hflow:=continuous_reverseSolutionPath prior hD hm heta hsu
  apply continuous_of_dominated
    (F:=fun (x : E) (w : VectorPath s u ι) => g (reverseSolutionPath prior hD hm heta hsu (x,w) ⟨u,hsu,le_rfl⟩))
    (μ:=vectorPathLaw hsu ι) (bound:=fun _ => ‖g‖)
    (fun x => (g.continuous.comp ((continuous_eval_const _).comp
      (hflow.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
    (fun _ => Eventually.of_forall (fun _ => g.norm_coe_le_norm _)) (integrable_const _)
  exact Eventually.of_forall (fun w => g.continuous.comp ((continuous_eval_const _).comp
    (hflow.comp (continuous_id.prodMk continuous_const))))

def localizationTestNumerator (u a : ℝ) (g : BoundedContinuousFunction E ℝ) (x : E) : ℝ :=
  ∫ p : E × E,quadraticWeight (Real.exp u) x p.1*g (coupledQuery u a x p.1 p.2)
    ∂prior.prod (stdGaussian E)

theorem integrable_localizationTestNumerator (u a : ℝ) (g : BoundedContinuousFunction E ℝ) (x : E) :
    Integrable (fun p : E × E => quadraticWeight (Real.exp u) x p.1*g (coupledQuery u a x p.1 p.2))
      (prior.prod (stdGaussian E)) := by
  apply (integrable_const ‖g‖).mono' (by unfold quadraticWeight coupledQuery estimateQuery; fun_prop)
  filter_upwards [] with p
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (quadraticWeight_pos _ _ _)]
  exact (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (quadraticWeight_pos _ _ _).le).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (quadraticWeight_le_one _ _ _) (norm_nonneg g))

theorem localization_test_eq_normalized (u a : ℝ) (g : BoundedContinuousFunction E ℝ) (x : E) :
    (∫ y,g y ∂localizationKernel prior u a x)=
      (normalizer prior u x)⁻¹*localizationTestNumerator prior u a g x := by
  have hi : Integrable (fun p : E × E => g (coupledQuery u a x p.1 p.2))
      ((posterior prior u x).prod (stdGaussian E)) := by
    apply (integrable_const ‖g‖).mono' (by unfold coupledQuery estimateQuery; fun_prop)
    exact Eventually.of_forall (fun _ => g.norm_coe_le_norm _)
  rw [localizationKernel_apply,integral_map (by unfold coupledQuery estimateQuery; fun_prop) g.continuous.aestronglyMeasurable,
    integral_prod _ hi,posterior_integral_eq_normalized]
  unfold localizationTestNumerator
  rw [integral_prod _ (integrable_localizationTestNumerator prior u a g x)]
  simp_rw [integral_const_mul]
  rfl

theorem continuous_localizationTestNumerator (u a : ℝ) (g : BoundedContinuousFunction E ℝ) :
    Continuous (localizationTestNumerator prior u a g) := by
  apply continuous_of_dominated
    (F:=fun (x : E) (p : E × E) => quadraticWeight (Real.exp u) x p.1*g (coupledQuery u a x p.1 p.2))
    (μ:=prior.prod (stdGaussian E)) (bound:=fun _ => ‖g‖)
    (fun x => (by unfold quadraticWeight coupledQuery estimateQuery; fun_prop))
    (fun x => ?_) (integrable_const _)
  · filter_upwards [] with p
    unfold quadraticWeight coupledQuery estimateQuery
    fun_prop
  · filter_upwards [] with p
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (quadraticWeight_pos _ _ _)]
    exact (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (quadraticWeight_pos _ _ _).le).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (quadraticWeight_le_one _ _ _) (norm_nonneg g))

theorem continuous_localization_test (hp : MemLp id 2 prior) (u a : ℝ) (g : BoundedContinuousFunction E ℝ) :
    Continuous (fun x => ∫ y,g y ∂localizationKernel prior u a x) := by
  have he : (fun x => ∫ y,g y ∂localizationKernel prior u a x)=
      fun x => (normalizer prior u x)⁻¹*localizationTestNumerator prior u a g x:=
    funext (localization_test_eq_normalized prior u a g)
  rw [he]
  have hn : Continuous (normalizer prior u):=continuous_iff_continuousAt.mpr
    (fun x => (hasFDerivAt_normalizer prior hp u x).continuousAt)
  exact (hn.inv₀ (fun x => (normalizer_pos prior u x).ne')).mul (continuous_localizationTestNumerator prior u a g)

end SqrtDiffusion.CurrentMatching.Observation
