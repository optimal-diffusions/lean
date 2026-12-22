import SqrtDiffusion.November.OccupationWeight
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Hölder for the literal clipped exponential, with cap 3q and unchanged moment exponent q. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript

theorem occupation_clipped_holder {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {q : ℝ} (hq : 1<q)
    (A Y : Ω → ℝ) (mA : Measurable A) (hA : ∀ω,0≤A ω)
    (hY : ∀ω,0≤Y ω) (mY : MemLp Y (ENNReal.ofReal q) P) :
    let W := fun ω => exp (min (A ω) (3*q))
    Integrable (fun ω => W ω*Y ω) P ∧
      (∫ω,W ω*Y ω ∂P)≤exp 3*(∫ω,W ω ∂P)*(∫ω,Y ω^q ∂P)^(1/q) := by
  intro W
  let p := conjExponent q
  have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hqp : q*(p-1)=p := by
    dsimp [p,conjExponent]
    field_simp [(sub_pos.2 hq).ne']
    ring
  have mW : Measurable W := (mA.min measurable_const).exp
  have hW1 ω : 1≤W ω := one_le_exp_iff.2 (le_min (hA ω) (by linarith))
  have hW0 ω : 0≤W ω := zero_le_one.trans (hW1 ω)
  have hWcap ω : W ω≤exp (3*q) := exp_le_exp.2 (min_le_right _ _)
  have hW : MemLp W (ENNReal.ofReal p) P := .of_bound mW.aestronglyMeasurable (exp (3*q))
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (hW0 ω)).le.trans (hWcap ω))
  have hWi : Integrable W P := .of_bound mW.aestronglyMeasurable (exp (3*q))
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (hW0 ω)).le.trans (hWcap ω))
  have hWP : Integrable (fun ω => W ω^p) P := by
    have hh := hW.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hpq.pos) ENNReal.ofReal_ne_top
    simpa only [W,Real.norm_eq_abs,abs_of_pos (exp_pos _),ENNReal.toReal_ofReal hpq.nonneg] using hh
  have hYq0 : 0≤∫ω,Y ω^q ∂P := integral_nonneg (fun ω => rpow_nonneg (hY ω) q)
  have hCap ω : W ω^p≤exp (3*p)*W ω := by
    change (exp (min (A ω) (3*q)))^p≤exp (3*p)*exp (min (A ω) (3*q))
    rw [← exp_mul,← exp_add]
    apply exp_le_exp.2
    have hh := mul_le_mul_of_nonneg_right (min_le_right (A ω) (3*q))
      (show 0≤p-1 by have := hpq.lt; linarith)
    nlinarith [hqp]
  have hMoment : (∫ω,W ω^p ∂P)≤exp (3*p)*(∫ω,W ω ∂P) := by
    simpa only [integral_const_mul] using integral_mono hWP (hWi.const_mul _) hCap
  have hEW : 1≤∫ω,W ω ∂P := by
    simpa using integral_mono (integrable_const (1:ℝ)) hWi hW1
  have hRoot : (∫ω,W ω^p ∂P)^(1/p)≤exp 3*(∫ω,W ω ∂P) := by
    apply (rpow_le_rpow (integral_nonneg (fun ω => rpow_nonneg (hW0 ω) p)) hMoment hpq.one_div_nonneg).trans
    rw [mul_rpow (exp_pos _).le (zero_le_one.trans hEW),←exp_mul,
      show (3*p)*(1/p)=3 by field_simp [hpq.ne_zero]]
    exact mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le hEW
      ((div_le_iff₀ hpq.pos).2 (by have := hpq.lt; linarith))) (exp_pos 3).le
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hW0) (ae_of_all _ hY) hW mY
  have iY : Integrable Y P := mY.integrable (by
    simpa only [←ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq.le)
  have iWY : Integrable (fun ω => W ω*Y ω) P := iY.bdd_mul mW.aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (hW0 ω)).le.trans (hWcap ω))
  refine ⟨iWY, hHolder.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hRoot (rpow_nonneg hYq0 _)

end DiffusionLower.CurrentManuscript
