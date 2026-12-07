import SqrtDiffusion.November.ReverseSpacetimeDynkin
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SqrtDiffusion.November

/-- Square of a compensated continuous observable. The last two terms have
mean zero when M is the true compensated martingale and D is adapted. -/
theorem dynkin_square_path (y g : ℝ → ℝ) (cy : Continuous y) (cg : Continuous g) (a t : ℝ) :
    let m := fun u ↦ y u-y a-(∫ v in a..u, g v)
    (m t)^2 = (y t)^2-(y a)^2-2*(∫ u in a..t, y u*g u)-2*y a*m t-
      2*(∫ u in a..t, g u*(m t-m u)) := by
  intro m
  let f := fun u ↦ y a+(∫ v in a..u, g v)+m t
  have ci : Continuous (fun u ↦ ∫ v in a..u, g v) :=
    (intervalIntegral.differentiable_integral_of_continuous cg).continuous
  have cm : Continuous m := (cy.sub continuous_const).sub ci
  have cf : Continuous f := (continuous_const.add ci).add continuous_const
  have hf u : HasDerivAt f (g u) u :=
    ((intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable a u) cg.aestronglyMeasurable.stronglyMeasurableAtFilter
      cg.continuousAt).const_add (y a)).add_const (m t)
  have der u : HasDerivAt (fun w ↦ (f w)^2) (2*(f u*g u)) u := by
    convert (hf u).pow 2 using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ der u)
    ((continuous_const.mul (cf.mul cg)).intervalIntegrable a t)
  have eq : (fun u ↦ 2*(f u*g u)) = fun u ↦ 2*(y u*g u + g u*(m t-m u)) := by
    funext u
    dsimp only [f,m]; ring
  rw [eq,intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f := fun u ↦ y u*g u) (g := fun u ↦ g u*(m t-m u)) ((cy.mul cg).intervalIntegrable _ _)
    ((cg.mul (continuous_const.sub cm)).intervalIntegrable _ _)] at h
  have ht : f t = y t := by dsimp only [f,m]; ring
  have ha : f a = y a+m t := by simp [f]
  rw [ht,ha] at h
  linarith only [h,show (y a+m t)^2=(y a)^2+2*y a*m t+(m t)^2 by ring]

/-- A past variable can test the increment of a true martingale at any two
comparable times, including on a closed interval with its subtype order. -/
theorem dynkin_past_mul {I Ω : Type*} [Preorder I] [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration I m) (M : I → Ω → ℝ) (hM : Martingale M ℱ P) (s t : I) (hst : s≤t)
    (A : Ω → ℝ) (hA : AEStronglyMeasurable[ℱ s] A P) (hi : Integrable (A*M t) P) :
    (∫ ω, A ω*(M t ω-M s ω) ∂P)=0 := by
  have e := (condExp_mul_of_aestronglyMeasurable_left hA hi (hM.integrable t)).trans
    (Filter.EventuallyEq.rfl.mul (hM.condExp_ae_eq hst))
  have ia : Integrable (A*M s) P := integrable_condExp.congr e
  simp_rw [mul_sub]
  rw [integral_sub (f := fun ω ↦ A ω*M t ω) (g := fun ω ↦ A ω*M s ω) hi ia,sub_eq_zero]
  exact (integral_condExp (f := A*M t) (ℱ.le s)).symm.trans (integral_congr_ae e)

end SqrtDiffusion.November
