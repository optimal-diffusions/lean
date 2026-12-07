import SqrtDiffusion.November.PersistenceStoppedSnapshot
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1000000
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Test the explicit excess measure against any nonnegative measurable
weight on the signal. This includes both its mass and its old centered second moment. -/
theorem persistence_excess_test (π₀ : Measure E) [IsProbabilityMeasure π₀] (s v cut : ℝ)
    (hv : 0≤v) (Z : ℝ→E) (mZ : Measurable Z) (B : E→ℝ≥0∞) (mB : Measurable B) :
    let ρ := fun u x => exp (posteriorLogDensity π₀ (s+u) (Z u) x)
    let R := fun u x => max (persistenceFlowScore π₀ (s+u) (Z u) x-cut) 0
    let e := fun x => exp (cut*v)*(∫ u in 0..v,ρ u x*R u x)
    (∫⁻ x,B x ∂π₀.withDensity (fun x => ENNReal.ofReal (e x))) ≤ ENNReal.ofReal (exp (cut*v))*
      ∫⁻ u in Ioc 0 v,(∫⁻ x,ENNReal.ofReal (R u x)*B x ∂posterior π₀ (s+u) (Z u)) := by
  intro ρ R e
  let m := (volume : Measure ℝ).restrict (Ioc 0 v)
  let c := ENNReal.ofReal (exp (cut*v))
  let F := fun x u => ENNReal.ofReal (ρ u x)*ENNReal.ofReal (R u x)
  have pair : Measurable (fun q : E×ℝ => (s+q.2,Z q.2)) := (measurable_const.add measurable_snd).prodMk (mZ.comp measurable_snd)
  have mn := (measurable_normalizer π₀).comp pair
  have mc := (measurable_posteriorCovariance π₀).comp pair
  have mu := (measurable_posteriorFluctuation π₀).comp (pair.prodMk measurable_fst)
  have md : Measurable (fun q : E×ℝ => ρ q.2 q.1) := by
    dsimp only [ρ,posteriorLogDensity]
    have nz : Measurable (fun q : E×ℝ => normalizer π₀ (s+q.2) (Z q.2)) := mn
    fun_prop (disch := assumption)
  have mr : Measurable (fun q : E×ℝ => R q.2 q.1) := by
    dsimp only [R,persistenceFlowScore]
    have mz : Measurable (fun q : E×ℝ => Z q.2) := mZ.comp measurable_snd
    have mw : Measurable (fun q : E×ℝ => posteriorFluctuation π₀ (s+q.2) (Z q.2) q.1) := mu
    have mv : Measurable (fun q : E×ℝ => posteriorCovariance π₀ (s+q.2) (Z q.2)) := mc
    fun_prop (disch := assumption)
  have mf : Measurable (Function.uncurry F) := (ENNReal.measurable_ofReal.comp md).mul (ENNReal.measurable_ofReal.comp mr)
  let G := fun x => c*∫⁻ u,F x u ∂m
  have mG : Measurable G := measurable_const.mul (Measurable.lintegral_prod_right' (ν:=m) mf)
  have major : π₀.withDensity (fun x => ENNReal.ofReal (e x))≤π₀.withDensity G := by
    apply withDensity_mono;apply ae_of_all;intro x
    dsimp only [e,G];rw [ENNReal.ofReal_mul (exp_pos _).le,intervalIntegral.integral_of_le hv]
    apply mul_le_mul_right
    by_cases h : Integrable (fun u => ρ u x*R u x) m
    · rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun u => mul_nonneg (exp_pos _).le (le_max_right _ 0))]
      exact le_of_eq (lintegral_congr (fun u => ENNReal.ofReal_mul (show 0≤ρ u x from (exp_pos _).le)))
    · rw [integral_undef h,ENNReal.ofReal_zero];exact bot_le
  apply (lintegral_mono' major le_rfl).trans
  rw [lintegral_withDensity_eq_lintegral_mul _ mG mB]
  let J := fun x u => F x u*B x
  have j : Measurable (Function.uncurry J) := mf.mul (mB.comp measurable_fst)
  have eq x : (G*(B: E→ℝ≥0∞)) x=c*∫⁻ u,J x u ∂m := by
    have mfx : Measurable (F x) := Measurable.comp (g:=Function.uncurry F) (f:=fun u : ℝ => (x,u)) mf (measurable_const.prodMk measurable_id)
    dsimp only [Pi.mul_apply,G,J];rw [lintegral_mul_const _ mfx,mul_assoc]
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap j.aemeasurable]
  apply mul_le_mul_right
  apply lintegral_mono;intro u
  dsimp only [];rw [posterior_eq_withDensity_exp_log]
  have mx : Measurable (fun x => ENNReal.ofReal (ρ u x)) := Measurable.comp (f:=fun x : E => (x,u)) (ENNReal.measurable_ofReal.comp md) (measurable_id.prodMk measurable_const)
  have rx : Measurable (fun x => ENNReal.ofReal (R u x)) := Measurable.comp (f:=fun x : E => (x,u)) (ENNReal.measurable_ofReal.comp mr) (measurable_id.prodMk measurable_const)
  change _ ≤ ∫⁻ x,((fun y => ENNReal.ofReal (R u y))*B) x ∂π₀.withDensity (fun x => ENNReal.ofReal (ρ u x))
  rw [lintegral_withDensity_eq_lintegral_mul _ mx (rx.mul mB)]
  apply lintegral_mono;intro x
  exact le_of_eq (mul_assoc _ _ _)
end SqrtDiffusion.November
