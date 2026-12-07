import SqrtDiffusion.Algorithm.NovemberFORSPosteriorIncrementMGF
import SqrtDiffusion.Algorithm.NovemberFORSHeatRatioCalculus
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Fractional-power interpolation retains the linear dependence of the
log-moment on its exponent. A fixed exp(C*d*) bound at every exponent
would not yield the CCDR mesh scale. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel

theorem lintegral_exp_scale_of_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → ℝ) (hF : Measurable F)
    (hF0 : ∀ w, 0 ≤ F w) (b r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hbound : (∫⁻ w, ENNReal.ofReal (Real.exp (F w)) ∂μ) ≤ ENNReal.ofReal (Real.exp b)) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (r*F w)) ∂μ) ≤ ENNReal.ofReal (Real.exp (r*b)) := by
  let f := fun w => Real.exp (F w)
  have hf : Integrable f μ :=
    ⟨hF.exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))).mpr
        (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hRf (w) : (f w)^r = Real.exp (r*F w) := by
    dsimp only [f]; rw [←Real.exp_mul,mul_comm]
  have hp : Integrable (fun w => Real.exp (r*F w)) μ := by
    apply hf.mono' ((hF.const_mul r).exp.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 (hF0 w))
  have hEq : (fun x : ℝ => x^r) ∘ f = fun w => Real.exp (r*F w) := funext hRf
  have hJ := (Real.concaveOn_rpow hr0 hr1).le_map_integral (Real.continuous_rpow_const hr0).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hf
    (show Integrable ((fun x : ℝ => x^r) ∘ f) μ from by rw [hEq]; exact hp)
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hbound
  rw [← ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have hI : (∫ w, f w ∂μ) ≤ Real.exp b := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hbound
  change (∫ w, ((fun x : ℝ => x^r) ∘ f) w ∂μ) ≤ (∫ w,f w ∂μ)^r at hJ
  rw [hEq] at hJ
  exact hJ.trans ((Real.rpow_le_rpow (integral_nonneg fun _ => (Real.exp_pos _).le) hI hr0).trans_eq
    (by rw [←Real.exp_mul,mul_comm]))

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem posteriorIncrement_bridge_intrinsic_scaled (μ : Measure E) [IsProbabilityMeasure μ]
    {u v δ c : ℝ} (hδ : 0<δ) (hvu : v≤u) (hv : v≤ -Real.log δ/2)
    (hc : 0≤c) (hc₁ : c≤1/32) :
    (∫⁻ w : E × E, ENNReal.ofReal (Real.exp (c *
      ‖Real.exp (v-u) • posteriorMean μ u w.1-posteriorMean μ v (reheat u v w.1 w.2)‖^2))
      ∂(outputLaw μ u).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp (512*c*intrinsicDimension (Fintype.card ι) δ μ.support)) := by
  let F := fun w : E × E => (1/32:ℝ) *
    ‖Real.exp (v-u) • posteriorMean μ u w.1-posteriorMean μ v (reheat u v w.1 w.2)‖^2
  have hmu := (measurable_posteriorMean μ).comp
    (show Measurable (fun w : E × E => (u,w.1)) from by fun_prop)
  have hmv := (measurable_posteriorMean μ).comp
    (show Measurable (fun w : E × E => (v,reheat u v w.1 w.2)) from by unfold reheat; fun_prop)
  have hF : Measurable F := by dsimp only [F]; fun_prop
  have hF0 : ∀ w, 0 ≤ F w := fun _ => mul_nonneg (by norm_num) (sq_nonneg _)
  have h := lintegral_exp_scale_of_top ((outputLaw μ u).prod (stdGaussian E)) F hF hF0
    (16*intrinsicDimension (Fintype.card ι) δ μ.support) (32*c) (by positivity)
    (show 32*c≤1 by linarith only [hc₁]) (posteriorIncrement_bridge_intrinsic μ hδ hvu hv)
  have he (w : E × E) : (32*c)*F w = c *
      ‖Real.exp (v-u) • posteriorMean μ u w.1-posteriorMean μ v (reheat u v w.1 w.2)‖^2 := by
    unfold F
    ring
  simp_rw [he] at h
  refine h.trans_eq ?_
  congr 2
  ring

end SqrtDiffusion.Channel
