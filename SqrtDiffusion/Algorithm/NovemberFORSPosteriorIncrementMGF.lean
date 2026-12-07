import SqrtDiffusion.Algorithm.NovemberFORSPosteriorIncrement

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem posteriorIncrement_exp_pointwise (μ : Measure E) [IsProbabilityMeasure μ]
    (u v : ℝ) (zc zh : E) :
    ENNReal.ofReal (Real.exp ((1/32:ℝ)*
      ‖Real.exp (v-u) • posteriorMean μ u zc - posteriorMean μ v zh‖^2)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp ((1/32:ℝ)*‖Real.exp v • x-posteriorMean μ v zh‖^2))
        ∂posterior μ u zc := by
  let f := fun x : E => (1/32:ℝ)*‖Real.exp v • x-posteriorMean μ v zh‖^2
  have hL : MemLp (fun x : E => Real.exp v • x-posteriorMean μ v zh) 2 (posterior μ u zc) :=
    ((memLp_posterior_nat μ u zc 2).const_smul (Real.exp v)).sub (memLp_const _)
  have hi : Integrable f (posterior μ u zc) := (hL.integrable_norm_pow').const_mul _
  have h := ofReal_exp_integral_le_lintegral_exp (posterior μ u zc) f (by dsimp [f]; fun_prop) hi
  rw [show (∫ x,f x ∂posterior μ u zc) =
      (1/32:ℝ)*(∫ x, ‖Real.exp v • x-posteriorMean μ v zh‖^2 ∂posterior μ u zc) by
        rw [show f = fun x => (1/32:ℝ)*‖Real.exp v • x-posteriorMean μ v zh‖^2 from rfl,
          integral_const_mul]] at h
  exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (posteriorIncrement_pointwise μ u v zc zh) (by norm_num)))).trans h

/-- Joint hotter-normalized posterior mean increment, an intrinsic bound
with no ambient RHS. Both observation clocks are measured in raw channel units. -/
theorem posteriorIncrement_bridge_intrinsic (μ : Measure E) [IsProbabilityMeasure μ]
    {u v δ : ℝ} (hδ : 0 < δ) (hvu : v ≤ u) (hv : v ≤ -Real.log δ/2) :
    (∫⁻ w : E × E, ENNReal.ofReal (Real.exp ((1/32:ℝ) *
      ‖Real.exp (v-u) • posteriorMean μ u w.1 - posteriorMean μ v (reheat u v w.1 w.2)‖^2))
      ∂(outputLaw μ u).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support)) := by
  let hot := fun w : (E × E) × E => (reheat u v w.1.1 w.2,w.1.2)
  let F := fun w : E × E => ENNReal.ofReal (Real.exp ((1/32:ℝ)*
    ‖Real.exp v • w.2-posteriorMean μ v w.1‖^2))
  let L := fun w : E × E => ENNReal.ofReal (Real.exp ((1/32:ℝ) *
    ‖Real.exp (v-u) • posteriorMean μ u w.1-posteriorMean μ v (reheat u v w.1 w.2)‖^2))
  have hhot : Measurable hot := by dsimp only [hot,reheat]; fun_prop
  have hmu := (measurable_posteriorMean μ).comp
    (show Measurable (fun w : E × E => (u,w.1)) from by fun_prop)
  have hmv := (measurable_posteriorMean μ).comp
    (show Measurable (fun w : E × E => (v,w.1)) from by fun_prop)
  have hmvg := (measurable_posteriorMean μ).comp
    (show Measurable (fun w : E × E => (v,reheat u v w.1 w.2)) from by unfold reheat; fun_prop)
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hL : Measurable L := by dsimp only [L]; fun_prop
  have hJ : (∫⁻ w, L w ∂(outputLaw μ u).prod (stdGaussian E)) ≤
      ∫⁻ w, F (hot w) ∂(jointLaw μ u).prod (stdGaussian E) := by
    rw [lintegral_prod _ hL.aemeasurable,
      lintegral_prod (fun w => F (hot w)) (hF.comp hhot).aemeasurable, ←posterior_disintegration μ u]
    rw [Measure.lintegral_compProd (show Measurable (fun w : E × E => ∫⁻ g, F (hot (w,g)) ∂stdGaussian E) from (hF.comp hhot).lintegral_prod_right')]
    apply lintegral_mono
    intro z
    have hf : Measurable (fun xg : E × E => F (hot ((z,xg.1),xg.2))) :=
      (hF.comp hhot).comp (by fun_prop)
    change (∫⁻ g, L (z,g) ∂stdGaussian E) ≤
      ∫⁻ x, ∫⁻ g, F (hot ((z,x),g)) ∂stdGaussian E ∂posterior μ u z
    rw [lintegral_lintegral_swap hf.aemeasurable]
    apply lintegral_mono
    intro g
    exact posteriorIncrement_exp_pointwise μ u v z (reheat u v z g)
  rw [← lintegral_map hF hhot, show Measure.map hot ((jointLaw μ u).prod (stdGaussian E)) = jointLaw μ v
    from reheat_joint μ hvu] at hJ
  refine hJ.trans ?_
  let Y := fun w : E × E => Real.exp ((1/32:ℝ)*posteriorTheta μ v w.1 w.2)
  have H : Integrable Y (jointLaw μ v) := (joint_theta_exp_integrable_and_bound μ v).1
  have H' : (∫ w, Y w ∂jointLaw μ v) ≤
      Real.exp (16*intrinsicDimension (Fintype.card ι) δ μ.support) :=
    joint_theta_exp_le_intrinsic μ hδ hv
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (Y w) ∂jointLaw μ v := by
      apply lintegral_mono
      intro w
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      change ‖Real.exp v • w.2-posteriorMean μ v w.1‖^2 ≤ posteriorTheta μ v w.1 w.2
      unfold posteriorTheta posteriorFluctuation
      exact le_add_of_nonneg_right (abs_nonneg _)
    _ = ENNReal.ofReal (∫ w,Y w ∂jointLaw μ v) :=
      (ofReal_integral_eq_lintegral_ofReal H (Filter.Eventually.of_forall fun w =>
        show 0 ≤ Y w from (Real.exp_pos _).le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal H'

end SqrtDiffusion.Channel
